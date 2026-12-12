module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N29.Lower.Residual.Nine.EarChordBellman

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Twin.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Priced
open Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle (Tables atCost ears good horizon passed rows)
open Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide (Radial bin cosine defaultFee edge limit phases threshold weightFromLimit weightFromLimit_eq_fold weightUsing)

def rowAt (start localIndex : ℕ) : Radial := ⟨(start+localIndex)%128,Nat.mod_lt _ (by decide)⟩

def entry (a : Array ℤ) (k : ℕ) (jump : Bool) (j : Radial) : ℤ :=
  a.getD (256*k+(if jump then 128 else 0)+j.val) defaultFee

def verified (two : Bool) (start width : ℕ) (a : Array ℤ) : Bool := decide
  (a.size=256*width ∧ ∀ k : Fin width,∀ b : Bool,∀ j : Radial,
    entry a k.val b j=weightUsing phases.get two b (rowAt start k.val) j)

private def radBinsVec : Vector Exact.Interval.Bounds 128 := Vector.ofFn bin
private def ordAngleVec : Vector ℚ 128 :=
  Vector.ofFn (fun j : Radial => DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (bin j))
private def ordGoodVec : Vector Bool 128 :=
  Vector.ofFn (fun j : Radial => DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.good false (bin j))

private def checkRowFalse (two : Bool) (a : Array ℤ) (k : ℕ) (i : Radial)
    (gi : Bool) (ai : ℚ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    if hj : j < 128 then
      let rj : Radial := ⟨j, hj⟩
      let w := if gi && ordGoodVec[j] then weightFromLimit two i rj (ai + ordAngleVec[j]) else defaultFee
      if entry a k false rj == w then checkRowFalse two a k i gi ai j else false
    else false

private def checkRowTrue (two : Bool) (a : Array ℤ) (k : ℕ) (i : Radial)
    (bi : Exact.Interval.Bounds) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    if hj : j < 128 then
      let rj : Radial := ⟨j, hj⟩
      let c := cosine bi radBinsVec[j]
      let L := DiskCovering.N29.Lower.Classification.TenInnerRadial.proposeAngle c
      let w := if Exact.Interval.InverseTrigUpper.acosCheck c L then weightFromLimit two i rj L else defaultFee
      if entry a k true rj == w then checkRowTrue two a k i bi j else false
    else false

private def checkRows (two : Bool) (start : ℕ) (a : Array ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let i := rowAt start k
    if checkRowFalse two a k i ordGoodVec[i.val] ordAngleVec[i.val] 128 &&
       checkRowTrue two a k i radBinsVec[i.val] 128 then
      checkRows two start a k
    else false

@[no_expose] def verifiedFast (two : Bool) (start width : ℕ) (a : Array ℤ) : Bool :=
  decide (a.size = 256 * width) && checkRows two start a width

private theorem bin_lo_pos (i : Radial) : 0 < (bin i).lo := by
  unfold bin edge DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain.ownerRange
    DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain.far B18.Classification.Eighteen.Chord.q
  have h1 : (0 : ℚ) ≤ (441631 / 100000 - (3609 / 800 - 1)) * (i.val : ℚ) ^ 2 / 128 ^ 2 := by positivity
  linarith

private theorem weightUsing_phases_false (two : Bool) (i j : Radial) :
    (if ordGoodVec[i.val] && ordGoodVec[j.val] then
      weightFromLimit two i j (ordAngleVec[i.val] + ordAngleVec[j.val])
    else defaultFee) = weightUsing phases.get two false i j := by
  have hgi : ordGoodVec[i.val] = DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.good false (bin i) := by
    simp [ordGoodVec]
  have hgj : ordGoodVec[j.val] = DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.good false (bin j) := by
    simp [ordGoodVec]
  have hai : ordAngleVec[i.val] = DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (bin i) := by
    simp [ordAngleVec]
  have haj : ordAngleVec[j.val] = DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (bin j) := by
    simp [ordAngleVec]
  rw [hgi, hgj, hai, haj, weightUsing, threshold, limit]
  have hp : decide (0 < (bin i).lo ∧ 0 < (bin j).lo) = true :=
    decide_eq_true ⟨bin_lo_pos i, bin_lo_pos j⟩
  rw [hp]
  simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  split_ifs
  · exact weightFromLimit_eq_fold two i j _
  · rfl

private theorem weightUsing_phases_true (two : Bool) (i j : Radial) :
    (let c := cosine radBinsVec[i.val] radBinsVec[j.val]
     let L := DiskCovering.N29.Lower.Classification.TenInnerRadial.proposeAngle c
     if Exact.Interval.InverseTrigUpper.acosCheck c L then
       weightFromLimit two i j L
     else defaultFee) = weightUsing phases.get two true i j := by
  have hbi : radBinsVec[i.val] = bin i := by simp [radBinsVec]
  have hbj : radBinsVec[j.val] = bin j := by simp [radBinsVec]
  dsimp only
  rw [hbi, hbj, weightUsing, threshold, limit]
  have hp : decide (0 < (bin i).lo ∧ 0 < (bin j).lo) = true :=
    decide_eq_true ⟨bin_lo_pos i, bin_lo_pos j⟩
  rw [hp]
  simp only [Bool.true_and, ↓reduceIte]
  split_ifs
  · exact weightFromLimit_eq_fold two i j _
  · rfl

private theorem checkRowFalse_iff (two : Bool) (a : Array ℤ) (k : ℕ) (i : Radial)
    (n : ℕ) (hn : n ≤ 128) :
    checkRowFalse two a k i ordGoodVec[i.val] ordAngleVec[i.val] n = true ↔
      ∀ j : Radial, j.val < n → entry a k false j = weightUsing phases.get two false i j := by
  induction n with
  | zero => simp [checkRowFalse]
  | succ m ih =>
    have hm : m < 128 := by omega
    rw [checkRowFalse]
    simp only [hm, ↓reduceDIte]
    rw [weightUsing_phases_false two i ⟨m, hm⟩]
    constructor
    · intro h j hj
      by_cases heq : entry a k false ⟨m, hm⟩ == weightUsing phases.get two false i ⟨m, hm⟩
      · simp only [heq, ↓reduceIte] at h
        have hprev := (ih (by omega)).mp h
        by_cases hjm : j.val < m
        · exact hprev j hjm
        · have hj_eq : j = ⟨m, hm⟩ := Fin.ext (show j.val = m by omega)
          rw [hj_eq]
          exact beq_iff_eq.mp heq
      · simp [heq] at h
    · intro h
      have hm_eq : entry a k false ⟨m, hm⟩ = weightUsing phases.get two false i ⟨m, hm⟩ :=
        h ⟨m, hm⟩ (Nat.lt_succ_self m)
      simp only [beq_iff_eq, hm_eq, ↓reduceIte]
      exact (ih (by omega)).mpr (fun j hj => h j (Nat.lt_succ_of_lt hj))

private theorem checkRowTrue_iff (two : Bool) (a : Array ℤ) (k : ℕ) (i : Radial)
    (n : ℕ) (hn : n ≤ 128) :
    checkRowTrue two a k i radBinsVec[i.val] n = true ↔
      ∀ j : Radial, j.val < n → entry a k true j = weightUsing phases.get two true i j := by
  induction n with
  | zero => simp [checkRowTrue]
  | succ m ih =>
    have hm : m < 128 := by omega
    rw [checkRowTrue]
    simp only [hm, ↓reduceDIte]
    have hw := weightUsing_phases_true two i ⟨m, hm⟩
    dsimp only at hw
    rw [hw]
    constructor
    · intro h j hj
      by_cases heq : entry a k true ⟨m, hm⟩ == weightUsing phases.get two true i ⟨m, hm⟩
      · simp only [heq, ↓reduceIte] at h
        have hprev := (ih (by omega)).mp h
        by_cases hjm : j.val < m
        · exact hprev j hjm
        · have hj_eq : j = ⟨m, hm⟩ := Fin.ext (show j.val = m by omega)
          rw [hj_eq]
          exact beq_iff_eq.mp heq
      · simp [heq] at h
    · intro h
      have hm_eq : entry a k true ⟨m, hm⟩ = weightUsing phases.get two true i ⟨m, hm⟩ :=
        h ⟨m, hm⟩ (Nat.lt_succ_self m)
      simp only [beq_iff_eq, hm_eq, ↓reduceIte]
      exact (ih (by omega)).mpr (fun j hj => h j (Nat.lt_succ_of_lt hj))

private theorem checkRows_iff (two : Bool) (start : ℕ) (a : Array ℤ) (n : ℕ) :
    checkRows two start a n = true ↔
      ∀ k : Fin n, ∀ b : Bool, ∀ j : Radial,
        entry a k.val b j = weightUsing phases.get two b (rowAt start k.val) j := by
  induction n with
  | zero =>
    simp only [checkRows, true_iff]
    intro k; exact Fin.elim0 k
  | succ m ih =>
    rw [checkRows]
    constructor
    · intro h k b j
      split_ifs at h with hcur
      obtain ⟨hf, ht⟩ := Bool.and_eq_true_iff.mp hcur
      by_cases hkm : k.val < m
      · exact (ih.mp h) ⟨k.val, hkm⟩ b j
      · have hke : k.val = m := by omega
        rw [hke]
        cases b
        · exact (checkRowFalse_iff two a m (rowAt start m) 128 le_rfl).mp hf j j.isLt
        · exact (checkRowTrue_iff two a m (rowAt start m) 128 le_rfl).mp ht j j.isLt
    · intro h
      have hf : checkRowFalse two a m (rowAt start m) ordGoodVec[(rowAt start m).val]
          ordAngleVec[(rowAt start m).val] 128 = true :=
        (checkRowFalse_iff two a m (rowAt start m) 128 le_rfl).mpr
          (fun j _ => h ⟨m, Nat.lt_succ_self m⟩ false j)
      have ht : checkRowTrue two a m (rowAt start m) radBinsVec[(rowAt start m).val] 128 = true :=
        (checkRowTrue_iff two a m (rowAt start m) 128 le_rfl).mpr
          (fun j _ => h ⟨m, Nat.lt_succ_self m⟩ true j)
      simp only [hf, ht, Bool.and_self, ↓reduceIte]
      exact ih.mpr (fun k b j => h ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ b j)

@[csimp] theorem verified_eq_fast : @verified = @verifiedFast := by
  funext two start width a
  apply Bool.eq_iff_iff.mpr
  unfold verified verifiedFast
  rw [decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq, checkRows_iff]

def accepted (two : Bool) (f : Bool→Radial→Radial→ℤ) (i : Radial) : Bool :=
  let W : Tables:=⟨Vector.ofFn (fun x=>Vector.ofFn (f false x)),Vector.ofFn (fun x=>Vector.ofFn (f true x))⟩
  good two i (atCost (rows W i (horizon two)) (ears two) i)

def acceptedTable (two : Bool) (W : Tables) (i : Radial) : Bool :=
  good two i (atCost (rows W i (horizon two)) (ears two) i)

theorem accepted_eq_table (two : Bool) (f : Bool→Radial→Radial→ℤ) (i : Radial) :
    accepted two f i = acceptedTable two ⟨Vector.ofFn (fun x=>Vector.ofFn (f false x)),Vector.ofFn (fun x=>Vector.ofFn (f true x))⟩ i := rfl

theorem close (two : Bool) (f : Bool→Radial→Radial→ℤ)
    (binding : ∀ b i j,f b i j=weightUsing phases.get two b i j)
    (budget : ∀ i,accepted two f i=true) : passed two=true := by
  have eq : f=weightUsing phases.get two := funext (fun b=>funext (fun i=>funext (binding b i)))
  rw [eq] at budget
  exact List.all_eq_true.mpr (fun i _=>budget i)

end DiskCovering.N29.Lower.B17.K10.Twin.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Priced
