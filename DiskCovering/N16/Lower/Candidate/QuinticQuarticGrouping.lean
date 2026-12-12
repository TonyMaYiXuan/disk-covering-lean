module

public import DiskCovering.N16.Lower.Candidate.QuinticFourierBinding
meta import DiskCovering.N16.Lower.Candidate.QuinticFourierBinding
public import DiskCovering.N16.Lower.NativeKernel
meta import DiskCovering.N16.Lower.NativeKernel

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace DiskCovering.N16.Lower.Candidate.QuinticQuarticGrouping

open DiskCovering.N16.Root

open scoped BigOperators
open Exact.Matrix.FiniteMatrixCertificate
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast
open DiskCovering.N16.Lower.Candidate.QuinticFourierBinding

abbrev AnchorIndex := Fin 12
abbrev ModeIndex := Fin 2278
abbrev QuarticIndex := (AnchorIndex × AnchorIndex) × (AnchorIndex × AnchorIndex)

def quarticDecode (n : Fin 20736) : QuarticIndex :=
  let i := n.val / 1728
  let r₁ := n.val % 1728
  let j := r₁ / 144
  let r₂ := r₁ % 144
  let k := r₂ / 12
  let l := r₂ % 12
  ((⟨i, by omega⟩, ⟨j, by omega⟩), (⟨k, by omega⟩, ⟨l, by omega⟩))

def quarticFlat (p : QuarticIndex) : Nat :=
  ((p.1.1.val * 12 + p.1.2.val) * 12 + p.2.1.val) * 12 + p.2.2.val

theorem quartic_flat_lt (p : QuarticIndex) : quarticFlat p < 20736 := by
  dsimp [quarticFlat]
  omega

def quarticModeIndices : Array Nat :=
  Array.ofFn (fun n : Fin 20736 =>
    modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency
      (quarticDecode n).1.1 (quarticDecode n).1.2
      (quarticDecode n).2.1 (quarticDecode n).2.2))

def quarticReferenceArray (keys : Array Nat) : Array Int :=
  let rec loop (n : Nat) (acc : Array Int) : Array Int :=
    if h : n < 20736 then
      let p := quarticDecode ⟨n, h⟩
      let m := keys[n]!
      loop (n+1)
        (acc.set! m (acc[m]! + quarticWork p.1.1 p.1.2 p.2.1 p.2.2))
    else acc
    termination_by 20736-n
  loop 0 (Array.replicate 2278 0)

def quarticModeCheck : Bool :=
  allFin (fun n : Fin 20736 =>
    let p := quarticDecode n
    decide (quarticModeIndices[n.val]! < 2278 ∧
      modeMatchesNat
        (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency
          p.1.1 p.1.2 p.2.1 p.2.2)
        (quarticModeIndices[n.val]!) = true))

private def arrayEqualityCheck (a b : Array Int) : Bool := decide (a = b)

private theorem arrayEqualityCheck_sound (a b : Array Int)
    (h : arrayEqualityCheck a b = true) : a = b := by
  unfold arrayEqualityCheck at h
  exact of_decide_eq_true h

private theorem arrayEqualityCheck_complete (a b : Array Int)
    (h : a = b) : arrayEqualityCheck a b = true := by
  unfold arrayEqualityCheck
  exact decide_eq_true h

@[no_expose] def quarticAccumulatorCheck : Bool :=
  arrayEqualityCheck quarticNumerators (quarticReferenceArray quarticModeIndices)

def quarticSemanticCheck : Bool := quarticModeCheck && quarticAccumulatorCheck

private theorem array_ofFn_get! {α : Type} [Inhabited α] {n : Nat}
    (f : Fin n → α) (i : Fin n) :
    (Array.ofFn f)[i.val]! = f i := by
  have hi : i.val < (Array.ofFn f).size := by
    rw [Array.size_ofFn]
    exact i.isLt
  rw [getElem!_pos (Array.ofFn f) i.val hi]
  exact Array.getElem_ofFn hi

private theorem quarticDecode_flat (p : QuarticIndex) :
    quarticDecode ⟨quarticFlat p, quartic_flat_lt p⟩ = p := by
  apply Prod.ext
  · apply Prod.ext <;> apply Fin.ext <;> dsimp [quarticDecode, quarticFlat] <;> omega
  · apply Prod.ext <;> apply Fin.ext <;> dsimp [quarticDecode, quarticFlat] <;> omega

private theorem quarticModeIndices_get_flat (i j k l : AnchorIndex) :
    quarticModeIndices[quarticFlat ((i, j), (k, l))]! =
      modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency i j k l) := by
  let n : Fin 20736 := ⟨quarticFlat ((i, j), (k, l)), quartic_flat_lt ((i, j), (k, l))⟩
  have h := array_ofFn_get! (fun n : Fin 20736 =>
    modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency
      (quarticDecode n).1.1 (quarticDecode n).1.2
      (quarticDecode n).2.1 (quarticDecode n).2.2)) n
  have hdec : quarticDecode n = ((i, j), (k, l)) := quarticDecode_flat ((i, j), (k, l))
  change quarticModeIndices[n.val]! = _
  unfold quarticModeIndices
  rw [h, hdec]

private def quarticRefRange (keys : Array Nat) (start : Nat) : Nat → Array Int → Array Int
  | 0, acc => acc
  | len + 1, acc =>
      if h : start < 20736 then
        let p := quarticDecode ⟨start, h⟩
        let m := keys[start]!
        quarticRefRange keys (start + 1) len
          (acc.set! m (acc[m]! + quarticWork p.1.1 p.1.2 p.2.1 p.2.2))
      else acc

private theorem quarticRefRange_add (keys : Array Nat) (start a b : Nat) (acc : Array Int)
    (hab : start + a ≤ 20736) :
    quarticRefRange keys start (a + b) acc =
      quarticRefRange keys (start + a) b (quarticRefRange keys start a acc) := by
  have aux : ∀ a start acc, start + a ≤ 20736 →
      quarticRefRange keys start (a + b) acc =
        quarticRefRange keys (start + a) b (quarticRefRange keys start a acc) := by
    intro a
    induction a with
    | zero =>
        intro start acc _
        simp [quarticRefRange]
    | succ a ih =>
        intro start acc hab
        have hlt : start < 20736 := by omega
        have heq : (a + 1) + b = (a + b) + 1 := by omega
        rw [heq, quarticRefRange, dite_eq_left hlt]
        rw [quarticRefRange, dite_eq_left hlt]
        rw [ih (start + 1) _ (by omega)]
        have hst : start + 1 + a = start + (a + 1) := by omega
        rw [hst]
  exact aux a start acc hab

private theorem quarticRefLoop_eq_range (keys : Array Nat) (n : Nat) (acc : Array Int)
    (hn : n ≤ 20736) :
    quarticReferenceArray.loop keys n acc = quarticRefRange keys n (20736 - n) acc := by
  have aux : ∀ r n acc, n + r = 20736 →
      quarticReferenceArray.loop keys n acc = quarticRefRange keys n r acc := by
    intro r
    induction r with
    | zero =>
        intro n acc hr
        have hn' : n = 20736 := by omega
        subst n
        rw [quarticReferenceArray.loop, dite_eq_right (by omega), quarticRefRange]
    | succ r ih =>
        intro n acc hr
        have hlt : n < 20736 := by omega
        rw [quarticReferenceArray.loop, dite_eq_left hlt, quarticRefRange, dite_eq_left hlt]
        exact ih (n + 1) _ (by omega)
  exact aux (20736 - n) n acc (by omega)

private theorem quarticLoopL_eq_range (i j k l : Nat)
    (hi : i < 12) (hj : j < 12) (hk : k < 12) (hl : l ≤ 12) (acc : Array Int) :
    quarticNumerators.loopI.loopJ.loopK.loopL i hi j hj k hk l acc =
      quarticRefRange quarticModeIndices (((i * 12 + j) * 12 + k) * 12 + l) (12 - l) acc := by
  have aux : ∀ r l acc, l + r = 12 →
      quarticNumerators.loopI.loopJ.loopK.loopL i hi j hj k hk l acc =
        quarticRefRange quarticModeIndices (((i * 12 + j) * 12 + k) * 12 + l) r acc := by
    intro r
    induction r with
    | zero =>
        intro l acc hr
        have hl' : l = 12 := by omega
        subst l
        rw [quarticNumerators.loopI.loopJ.loopK.loopL, dite_eq_right (by omega), quarticRefRange]
    | succ r ih =>
        intro l acc hr
        have hlt : l < 12 := by omega
        let idx := ((i * 12 + j) * 12 + k) * 12 + l
        have hidx : idx < 20736 := by dsimp [idx]; omega
        rw [quarticNumerators.loopI.loopJ.loopK.loopL, dite_eq_left hlt,
            quarticRefRange, dite_eq_left hidx]
        have hflat : quarticFlat ((⟨i, hi⟩, ⟨j, hj⟩), (⟨k, hk⟩, ⟨l, hlt⟩)) = idx := rfl
        have hdec : quarticDecode ⟨idx, hidx⟩ = ((⟨i, hi⟩, ⟨j, hj⟩), (⟨k, hk⟩, ⟨l, hlt⟩)) := by
          simpa [hflat] using quarticDecode_flat ((⟨i, hi⟩, ⟨j, hj⟩), (⟨k, hk⟩, ⟨l, hlt⟩))
        have hkey : quarticModeIndices[idx]! =
            modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency
              ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hlt⟩) := by
          simpa [hflat] using quarticModeIndices_get_flat ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hlt⟩
        have hstep : addQuartic ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hlt⟩ acc =
            acc.set! quarticModeIndices[idx]!
              (acc[quarticModeIndices[idx]!]! +
                quarticWork (quarticDecode ⟨idx, hidx⟩).1.1 (quarticDecode ⟨idx, hidx⟩).1.2
                  (quarticDecode ⟨idx, hidx⟩).2.1 (quarticDecode ⟨idx, hidx⟩).2.2) := by
          unfold addQuartic
          rw [hdec, hkey]
        dsimp only
        rw [hstep]
        have hnext : ((i * 12 + j) * 12 + k) * 12 + (l + 1) = idx + 1 := by dsimp [idx]; omega
        rw [ih (l + 1) _ (by omega), hnext]
  exact aux (12 - l) l acc (by omega)

private theorem quarticLoopK_eq_range (i j k : Nat)
    (hi : i < 12) (hj : j < 12) (hk : k ≤ 12) (acc : Array Int) :
    quarticNumerators.loopI.loopJ.loopK i hi j hj k acc =
      quarticRefRange quarticModeIndices (((i * 12 + j) * 12 + k) * 12) (12 * (12 - k)) acc := by
  have aux : ∀ r k acc, k + r = 12 →
      quarticNumerators.loopI.loopJ.loopK i hi j hj k acc =
        quarticRefRange quarticModeIndices (((i * 12 + j) * 12 + k) * 12) (12 * r) acc := by
    intro r
    induction r with
    | zero =>
        intro k acc hr
        have hk' : k = 12 := by omega
        subst k
        rw [quarticNumerators.loopI.loopJ.loopK, dite_eq_right (by omega), Nat.mul_zero,
            quarticRefRange]
    | succ r ih =>
        intro k acc hr
        have hlt : k < 12 := by omega
        rw [quarticNumerators.loopI.loopJ.loopK, dite_eq_left hlt]
        have hL := quarticLoopL_eq_range i j k 0 hi hj hlt (by omega) acc
        simp only [Nat.add_zero, Nat.sub_zero] at hL
        rw [hL, ih (k + 1) _ (by omega)]
        have hmul : 12 * (r + 1) = 12 + 12 * r := by omega
        have hstart : ((i * 12 + j) * 12 + k) * 12 + 12 = ((i * 12 + j) * 12 + (k + 1)) * 12 := by
          omega
        rw [hmul, quarticRefRange_add quarticModeIndices _ 12 (12 * r) acc (by omega), hstart]
  exact aux (12 - k) k acc (by omega)

private theorem quarticLoopJ_eq_range (i j : Nat)
    (hi : i < 12) (hj : j ≤ 12) (acc : Array Int) :
    quarticNumerators.loopI.loopJ i hi j acc =
      quarticRefRange quarticModeIndices ((i * 12 + j) * 144) (144 * (12 - j)) acc := by
  have aux : ∀ r j acc, j + r = 12 →
      quarticNumerators.loopI.loopJ i hi j acc =
        quarticRefRange quarticModeIndices ((i * 12 + j) * 144) (144 * r) acc := by
    intro r
    induction r with
    | zero =>
        intro j acc hr
        have hj' : j = 12 := by omega
        subst j
        rw [quarticNumerators.loopI.loopJ, dite_eq_right (by omega), Nat.mul_zero,
            quarticRefRange]
    | succ r ih =>
        intro j acc hr
        have hlt : j < 12 := by omega
        rw [quarticNumerators.loopI.loopJ, dite_eq_left hlt]
        have hK := quarticLoopK_eq_range i j 0 hi hlt (by omega) acc
        have hstart0 : ((i * 12 + j) * 12 + 0) * 12 = (i * 12 + j) * 144 := by omega
        have hlen0 : 12 * (12 - 0) = 144 := by decide
        rw [hstart0, hlen0] at hK
        rw [hK, ih (j + 1) _ (by omega)]
        have hmul : 144 * (r + 1) = 144 + 144 * r := by omega
        have hstart : (i * 12 + j) * 144 + 144 = (i * 12 + (j + 1)) * 144 := by omega
        rw [hmul, quarticRefRange_add quarticModeIndices _ 144 (144 * r) acc (by omega), hstart]
  exact aux (12 - j) j acc (by omega)

private theorem quarticLoopI_eq_range (i : Nat) (hi : i ≤ 12) (acc : Array Int) :
    quarticNumerators.loopI i acc =
      quarticRefRange quarticModeIndices (i * 1728) (1728 * (12 - i)) acc := by
  have aux : ∀ r i acc, i + r = 12 →
      quarticNumerators.loopI i acc =
        quarticRefRange quarticModeIndices (i * 1728) (1728 * r) acc := by
    intro r
    induction r with
    | zero =>
        intro i acc hr
        have hi' : i = 12 := by omega
        subst i
        rw [quarticNumerators.loopI, dite_eq_right (by omega), Nat.mul_zero,
            quarticRefRange]
    | succ r ih =>
        intro i acc hr
        have hlt : i < 12 := by omega
        rw [quarticNumerators.loopI, dite_eq_left hlt]
        have hJ := quarticLoopJ_eq_range i 0 hlt (by omega) acc
        have hstart0 : (i * 12 + 0) * 144 = i * 1728 := by omega
        have hlen0 : 144 * (12 - 0) = 1728 := by decide
        rw [hstart0, hlen0] at hJ
        rw [hJ, ih (i + 1) _ (by omega)]
        have hmul : 1728 * (r + 1) = 1728 + 1728 * r := by omega
        have hstart : i * 1728 + 1728 = (i + 1) * 1728 := by omega
        rw [hmul, quarticRefRange_add quarticModeIndices _ 1728 (1728 * r) acc (by omega), hstart]
  exact aux (12 - i) i acc (by omega)

def quarticModeIndicesFast : Array Nat :=
  DiskCovering.N16.Lower.NativeKernel.quarticModeIndicesNative
    sortedModeKeys sortedModeIndices

@[csimp] theorem quarticModeIndices_eq_fast :
    quarticModeIndices = quarticModeIndicesFast := by
  unfold quarticModeIndices quarticModeIndicesFast
    DiskCovering.N16.Lower.NativeKernel.quarticModeIndicesNative
  congr 1
  funext n
  dsimp only [quarticDecode]
  rw [modeIndexOf_eq_key, ← quarticFreqKey_eq]

private theorem quartic_accumulator_binding_core :
    quarticNumerators = quarticReferenceArray quarticModeIndices := by
  unfold quarticNumerators quarticReferenceArray
  rw [quarticLoopI_eq_range 0 (by omega), quarticRefLoop_eq_range quarticModeIndices 0 _ (by omega)]

private def quarticPosOk (pos : ModeIndex) : Bool :=
  let m := sortedModeIndices[pos.val]!
  if hm : m < 2278 then
    let f := (DiskCovering.N16.Lower.Candidate.QuinticData.modes ⟨m, hm⟩).frequency
    decide (sortedModeKeys[pos.val]! = frequencyKey f ∧
      ∀ d : AnchorIndex, -2 ≤ f d ∧ f d ≤ 2)
  else false

private def quarticPosCheck : Bool :=
  allFin (fun pos : ModeIndex => quarticPosOk pos = true)

private theorem quarticPosCheck_true : quarticPosCheck = true := by
  native_decide

private theorem quarticPos_sound (pos : ModeIndex) :
    ∃ (hm : sortedModeIndices[pos.val]! < 2278),
      sortedModeKeys[pos.val]! =
        frequencyKey (DiskCovering.N16.Lower.Candidate.QuinticData.modes ⟨sortedModeIndices[pos.val]!, hm⟩).frequency ∧
      ∀ d : AnchorIndex,
        -2 ≤ (DiskCovering.N16.Lower.Candidate.QuinticData.modes ⟨sortedModeIndices[pos.val]!, hm⟩).frequency d ∧
          (DiskCovering.N16.Lower.Candidate.QuinticData.modes ⟨sortedModeIndices[pos.val]!, hm⟩).frequency d ≤ 2 := by
  have h := (allFin_eq_true_iff _).mp (by simpa [quarticPosCheck] using quarticPosCheck_true) pos
  dsimp only [quarticPosOk] at h
  split_ifs at h with hm
  · exact ⟨hm, of_decide_eq_true h⟩

private def checkQuarticsHit (n : Nat) : Bool :=
  if n < 20736 then
    let i := n / 1728
    let r1 := n % 1728
    let j := r1 / 144
    let r2 := r1 % 144
    let k := r2 / 12
    let l := r2 % 12
    let key := DiskCovering.N16.Lower.NativeKernel.quarticFreqKey i j k l
    let pos := DiskCovering.N16.Lower.NativeKernel.modeSearch sortedModeKeys key 0 2278
    if pos < 2278 && sortedModeKeys[pos]! == key then
      checkQuarticsHit (n + 1)
    else false
  else true
termination_by 20736 - n

private theorem checkQuarticsHit_true : checkQuarticsHit 0 = true := by
  native_decide

private theorem checkQuarticsHit_sound (n : Fin 20736) :
    let p := quarticDecode n
    let key := DiskCovering.N16.Lower.NativeKernel.quarticFreqKey
      p.1.1.val p.1.2.val p.2.1.val p.2.2.val
    let pos := DiskCovering.N16.Lower.NativeKernel.modeSearch sortedModeKeys key 0 2278
    pos < 2278 ∧ sortedModeKeys[pos]! = key := by
  have aux : ∀ r a, a + r = 20736 → checkQuarticsHit a = true →
      ∀ m, a ≤ m → m < 20736 →
        let i := m / 1728
        let r1 := m % 1728
        let j := r1 / 144
        let r2 := r1 % 144
        let k := r2 / 12
        let l := r2 % 12
        let key := DiskCovering.N16.Lower.NativeKernel.quarticFreqKey i j k l
        let pos := DiskCovering.N16.Lower.NativeKernel.modeSearch sortedModeKeys key 0 2278
        pos < 2278 ∧ sortedModeKeys[pos]! = key := by
    intro r
    induction r with
    | zero =>
        intro a ha _ m ham hm
        omega
    | succ r ih =>
        intro a ha hchk m ham hm
        have hlt : a < 20736 := by omega
        rw [checkQuarticsHit, ite_eq_left hlt] at hchk
        dsimp only at hchk
        split_ifs at hchk with hcond
        · by_cases hma : m = a
          · subst m
            simpa [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using hcond
          · exact ih (a + 1) (by omega) hchk m (by omega) hm
  simpa [quarticDecode] using aux 20736 0 rfl checkQuarticsHit_true n.val (Nat.zero_le _) n.isLt

private theorem base5_sum_inj :
    ∀ n (da db : Nat → Nat),
      (∀ i < n, da i < 5 ∧ db i < 5) →
      (∑ i ∈ Finset.range n, da i * 5 ^ i = ∑ i ∈ Finset.range n, db i * 5 ^ i) →
      ∀ i < n, da i = db i := by
  intro n
  induction n with
  | zero =>
      intro _ _ _ _ i hi
      omega
  | succ n ih =>
      intro da db hbd hsum i hi
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hsum
      have hfactor : ∀ (f : Nat → Nat),
          ∑ k ∈ Finset.range n, f (k + 1) * 5 ^ (k + 1) =
            5 * ∑ k ∈ Finset.range n, f (k + 1) * 5 ^ k := by
        intro f
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [hfactor da, hfactor db] at hsum
      simp only [pow_zero, Nat.mul_one] at hsum
      have h0 : da 0 < 5 ∧ db 0 < 5 := hbd 0 (Nat.zero_lt_succ n)
      have hd0 : da 0 = db 0 := by omega
      have htail : ∑ k ∈ Finset.range n, da (k + 1) * 5 ^ k =
          ∑ k ∈ Finset.range n, db (k + 1) * 5 ^ k := by omega
      cases i with
      | zero => exact hd0
      | succ i =>
          exact ih (fun k => da (k + 1)) (fun k => db (k + 1))
            (fun k hk => hbd (k + 1) (Nat.succ_lt_succ hk)) htail i (Nat.lt_of_succ_lt_succ hi)

private theorem frequencyKey_inj (a b : AnchorIndex → Int)
    (ha : ∀ d : AnchorIndex, -2 ≤ a d ∧ a d ≤ 2)
    (hb : ∀ d : AnchorIndex, -2 ≤ b d ∧ b d ≤ 2)
    (hkey : frequencyKey a = frequencyKey b) :
    ∀ d : AnchorIndex, a d = b d := by
  let da : Nat → Nat := fun i => if h : i < 12 then (a ⟨i, h⟩ + 2).toNat else 0
  let db : Nat → Nat := fun i => if h : i < 12 then (b ⟨i, h⟩ + 2).toNat else 0
  have hsum : ∑ i ∈ Finset.range 12, da i * 5 ^ i = ∑ i ∈ Finset.range 12, db i * 5 ^ i := by
    have hcongr : ∀ (g : AnchorIndex → Int) (dg : Nat → Nat),
        (∀ i (hi : i < 12), dg i = (g ⟨i, hi⟩ + 2).toNat) →
        ∑ i ∈ Finset.range 12, dg i * 5 ^ i = frequencyKey g := by
      intro g dg hdg
      unfold frequencyKey
      rw [← Fin.sum_univ_eq_sum_range (fun i => dg i * 5 ^ i) 12]
      apply Finset.sum_congr rfl
      intro i _
      rw [hdg i.val i.isLt]
    rw [hcongr a da (fun i hi => by dsimp only [da]; rw [dite_eq_left hi]),
        hcongr b db (fun i hi => by dsimp only [db]; rw [dite_eq_left hi])]
    exact hkey
  have hbd : ∀ i < 12, da i < 5 ∧ db i < 5 := by
    intro i hi
    dsimp only [da, db]
    rw [dite_eq_left hi, dite_eq_left hi]
    have hai := ha ⟨i, hi⟩
    have hbi := hb ⟨i, hi⟩
    omega
  have heq := base5_sum_inj 12 da db hbd hsum
  intro d
  have hdd := heq d.val d.isLt
  dsimp only [da, db] at hdd
  rw [dite_eq_left d.isLt, dite_eq_left d.isLt, Fin.eta] at hdd
  have had := ha d
  have hbd' := hb d
  omega

private theorem firstSignAux_pm_one (a : AnchorIndex → Int) (n : Nat) :
    firstSignAux a n = 1 ∨ firstSignAux a n = -1 := by
  have aux : ∀ r n, n + r = 12 → firstSignAux a n = 1 ∨ firstSignAux a n = -1 := by
    intro r
    induction r with
    | zero =>
        intro n hr
        have hn : n = 12 := by omega
        subst n
        rw [firstSignAux, dite_eq_right (by omega)]
        exact Or.inl rfl
    | succ r ih =>
        intro n hr
        have hlt : n < 12 := by omega
        rw [firstSignAux, dite_eq_left hlt]
        dsimp only
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact ih (n + 1) (by omega)
  by_cases hn : n ≤ 12
  · exact aux (12 - n) n (by omega)
  · rw [firstSignAux, dite_eq_right (by omega)]
    exact Or.inl rfl

private theorem quarticFrequency_bounds (i j k l d : AnchorIndex) :
    -2 ≤ DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency i j k l d ∧
      DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency i j k l d ≤ 2 := by
  unfold DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency
    DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.canonicalFrequency
  rcases firstSignAux_pm_one (rawQuarticFrequency i j k l) 0 with hs | hs <;>
    · rw [hs]
      unfold DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.rawQuarticFrequency
      split_ifs <;> omega

section
attribute [local irreducible] DiskCovering.N16.Lower.Candidate.QuinticData.words DiskCovering.N16.Lower.Candidate.QuinticData.modes
  DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.sortedModeKeys
  DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.sortedModeIndices
  DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency

private theorem modeMatches_complete (a : AnchorIndex → Int) (m : ModeIndex)
    (h : ∀ i : AnchorIndex, (DiskCovering.N16.Lower.Candidate.QuinticData.modes m).frequency i = a i) :
    modeMatches a m = true := by
  unfold modeMatches
  exact decide_eq_true h

private theorem modeMatchesNat_complete (a : AnchorIndex → Int) (n : Nat) (hn : n < 2278)
    (h : ∀ i : AnchorIndex, (DiskCovering.N16.Lower.Candidate.QuinticData.modes ⟨n, hn⟩).frequency i = a i) :
    modeMatchesNat a n = true := by
  unfold modeMatchesNat
  rw [dite_eq_left hn]
  exact modeMatches_complete a ⟨n, hn⟩ h

private theorem quarticModeEntry_ok (n : Fin 20736) :
    quarticModeIndices[n.val]! < 2278 ∧
      modeMatchesNat
        (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency
          (quarticDecode n).1.1 (quarticDecode n).1.2
          (quarticDecode n).2.1 (quarticDecode n).2.2)
        quarticModeIndices[n.val]! = true := by
  have hmIdx : quarticModeIndices[n.val]! =
      modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency
        (quarticDecode n).1.1 (quarticDecode n).1.2
        (quarticDecode n).2.1 (quarticDecode n).2.2) := by
    unfold quarticModeIndices
    exact array_ofFn_get! _ n
  rw [hmIdx, modeIndexOf_eq_key,
      ← quarticFreqKey_eq (quarticDecode n).1.1 (quarticDecode n).1.2
          (quarticDecode n).2.1 (quarticDecode n).2.2]
  set key := DiskCovering.N16.Lower.NativeKernel.quarticFreqKey
    (quarticDecode n).1.1.val (quarticDecode n).1.2.val
    (quarticDecode n).2.1.val (quarticDecode n).2.2.val
  set pos := DiskCovering.N16.Lower.NativeKernel.modeSearch sortedModeKeys key 0 2278
  have hhit := checkQuarticsHit_sound n
  dsimp only at hhit
  change pos < 2278 ∧ sortedModeKeys[pos]! = key at hhit
  unfold DiskCovering.N16.Lower.NativeKernel.modeIndexOfKey
  dsimp only
  rw [ite_eq_left (by rw [decide_eq_true hhit.1, beq_iff_eq.mpr hhit.2]; rfl)]
  have hpos := quarticPos_sound ⟨pos, hhit.1⟩
  dsimp only at hpos
  rcases hpos with ⟨hm, hposKey, hposBd⟩
  refine ⟨hm, modeMatchesNat_complete _ _ hm ?_⟩
  have hkeyEq :
      frequencyKey (DiskCovering.N16.Lower.Candidate.QuinticData.modes ⟨sortedModeIndices[pos]!, hm⟩).frequency =
        frequencyKey (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency
          (quarticDecode n).1.1 (quarticDecode n).1.2
          (quarticDecode n).2.1 (quarticDecode n).2.2) := by
    rw [← hposKey, hhit.2]
    dsimp only [key]
    exact quarticFreqKey_eq (quarticDecode n).1.1 (quarticDecode n).1.2
      (quarticDecode n).2.1 (quarticDecode n).2.2
  exact frequencyKey_inj _ _ hposBd
    (quarticFrequency_bounds (quarticDecode n).1.1 (quarticDecode n).1.2
      (quarticDecode n).2.1 (quarticDecode n).2.2) hkeyEq

end

private theorem quarticModeCheck_native_true : quarticModeCheck = true := by
  unfold quarticModeCheck
  exact (allFin_eq_true_iff _).mpr (fun n => decide_eq_true (quarticModeEntry_ok n))

section
attribute [local irreducible] quarticModeIndices quarticReferenceArray quarticNumerators

theorem quarticSemanticCheck_true : quarticSemanticCheck = true := by
  have h1 : quarticModeCheck = true := quarticModeCheck_native_true
  have h2 : quarticAccumulatorCheck = true := by
    unfold quarticAccumulatorCheck
    exact arrayEqualityCheck_complete quarticNumerators
      (quarticReferenceArray quarticModeIndices) quartic_accumulator_binding_core
  unfold quarticSemanticCheck
  rw [h1, h2]
  rfl

private theorem mode_decide_projection (keys : Array Nat) (test : Fin 20736 → Nat → Bool)
    (accepted : allFin (fun n : Fin 20736 =>
      decide (keys[n.val]! < 2278 ∧ test n keys[n.val]! = true)) = true)
    (n : Fin 20736) : keys[n.val]! < 2278 ∧ test n keys[n.val]! = true := by
  have h := (allFin_eq_true_iff _).mp accepted n
  exact of_decide_eq_true h

private abbrev quarticModeTest (n : Fin 20736) (m : Nat) : Bool :=
  let p := quarticDecode n
  modeMatchesNat
    (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency p.1.1 p.1.2 p.2.1 p.2.2) m

private theorem mode_matches_at (keys : Array Nat)
    (accepted : ∀ n : Fin 20736, keys[n.val]! < 2278 ∧ quarticModeTest n keys[n.val]! = true)
    (i j k l : AnchorIndex) :
    modeMatches (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency i j k l)
      ⟨keys[quarticFlat ((i,j),(k,l))]!,
        (accepted ⟨quarticFlat ((i,j),(k,l)), quartic_flat_lt ((i,j),(k,l))⟩).1⟩ = true := by
  let n : Fin 20736 :=
    ⟨quarticFlat ((i,j),(k,l)), quartic_flat_lt ((i,j),(k,l))⟩
  have hflat : quarticDecode n = ((i,j),(k,l)) := quarticDecode_flat ((i, j), (k, l))
  have hc := (accepted n).2
  unfold quarticModeTest at hc
  dsimp only at hc
  rw [hflat] at hc
  unfold modeMatchesNat at hc
  rw [dite_eq_left (accepted n).1] at hc
  exact hc

theorem quartic_mode_check_true : quarticModeCheck = true := by
  have accepted := quarticSemanticCheck_true
  unfold quarticSemanticCheck at accepted
  exact (Bool.and_eq_true_iff.mp accepted).1

theorem quartic_accumulator_check_true : quarticAccumulatorCheck = true := by
  have accepted := quarticSemanticCheck_true
  unfold quarticSemanticCheck at accepted
  exact (Bool.and_eq_true_iff.mp accepted).2

private theorem quartic_mode_entry_checked (n : Fin 20736) :
    quarticModeIndices[n.val]! < 2278 ∧ quarticModeTest n quarticModeIndices[n.val]! = true := by
  have check := quartic_mode_check_true
  unfold quarticModeCheck at check
  exact mode_decide_projection quarticModeIndices quarticModeTest check n

theorem quartic_mode_index_lt (n : Fin 20736) :
    quarticModeIndices[n.val]! < 2278 :=
  (quartic_mode_entry_checked n).1

theorem quartic_mode_has_mode (i j k l : AnchorIndex) :
    modeMatches (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency i j k l)
      ⟨quarticModeIndices[quarticFlat ((i,j),(k,l))]!, by
        exact quartic_mode_index_lt
          ⟨quarticFlat ((i,j),(k,l)), quartic_flat_lt ((i,j),(k,l))⟩⟩ = true :=
  mode_matches_at quarticModeIndices (quartic_mode_entry_checked) i j k l

theorem quartic_accumulator_binding :
    quarticNumerators = quarticReferenceArray quarticModeIndices := by
  have check := quartic_accumulator_check_true
  unfold quarticAccumulatorCheck at check
  exact arrayEqualityCheck_sound quarticNumerators (quarticReferenceArray quarticModeIndices) check

end
end DiskCovering.N16.Lower.Candidate.QuinticQuarticGrouping
