module

public import DiskCovering.N24.Lower.B15.Circle.SixEnvelope
public import DiskCovering.N24.Lower.B15.Circle.SixPriceAngular
public import DiskCovering.N24.Lower.B15.Circle.RadialSound
public import DiskCovering.N24.Lower.B15.Circle.RadMinPayBridge
public import DiskCovering.N24.Lower.NativeKernel
meta import DiskCovering.N24.Lower.B15.Circle.SixEnvelope
meta import DiskCovering.N24.Lower.B15.Circle.SixPriceAngular
meta import DiskCovering.N24.Lower.B15.Circle.RadialSound
meta import DiskCovering.N24.Lower.B15.Circle.RadMinPayBridge
meta import DiskCovering.N24.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle.SixPrice
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy DiskCovering.Energy.Simplex.QuinticSimplex
open DiskCovering.N24.Lower.NativeKernel
open DiskCovering.N24.Lower.B15.Circle.RadMinPayBridge
open scoped BigOperators

private def sixPairEnds : Array (Nat × Nat) :=
  Array.ofFn (n := 15) fun p => ((ends p).1.val, (ends p).2.val)

private theorem envTable_strict_adj :
    (List.range (DiskCovering.N24.Lower.B15.Circle.SixEnvelope.table.size - 1)).all (fun i =>
      decide ((DiskCovering.N24.Lower.B15.Circle.SixEnvelope.table.getD i 0).toNat / 200000 <
              (DiskCovering.N24.Lower.B15.Circle.SixEnvelope.table.getD (i + 1) 0).toNat / 200000)) = true := by
  native_decide

private theorem envTable_size_lt : DiskCovering.N24.Lower.B15.Circle.SixEnvelope.table.size < 2 ^ 30 := by
  native_decide

private theorem sixPriceCheckAll_native :
    sixPriceCheckAll loTable hiTable sixPairEnds
      DiskCovering.N24.Lower.B15.Circle.SixPriceData.registry DiskCovering.N24.Lower.B15.Circle.SixPriceData.seeds DiskCovering.N24.Lower.B15.Circle.SixPriceData.chords
      DiskCovering.N24.Lower.B15.Circle.SixEnvelope.table DiskCovering.N24.Lower.B15.Circle.SixGuardData.words
      (Rat.ofInt (Int.ofNat massScale))
      (Rat.ofInt (Int.ofNat (2 * coeffScale)))
      (1 - 9 * Radial.SevenGapData.cap) = true := by
  native_decide

noncomputable section

abbrev Trial := DiskCovering.N24.Lower.B15.Circle.SixEnvelope.Trial
abbrev Bin := DiskCovering.N24.Lower.B15.Circle.RadiusPrice.Bin
def mark (m : Trial) : Mark := ⟨(DiskCovering.N24.Lower.B15.Circle.SixPriceData.registry.getD (3*m.val) 0).toNat%37,by omega⟩
def price (m : Trial) : ℚ := (DiskCovering.N24.Lower.B15.Circle.SixPriceData.registry.getD (3*m.val+1) 0:ℚ) /
    (DiskCovering.N24.Lower.B15.Circle.SixPriceData.registry.getD (3*m.val+2) 0:ℚ)
def weight (m : Trial) (p : PairId) : ℚ := (stiff (mark m) p:ℚ)/massScale
def co (v : Idx) (p : PairId) : ℚ := 1-(chord p (count v p):ℚ)/(2*coeffScale)
abbrev tuple (a b c d e : Fin 6) : Idx := ![a,b,c,d,e]
def reference (m : Trial) (v : Idx) (j : Fin 6) : ℚ :=
  let rank := ∑ t : Fin 5, ((v t).val+t.val).choose (t.val+1)
  (DiskCovering.N24.Lower.B15.Circle.SixPriceData.seeds.getD (6*(252*m.val+rank)+j.val) 0:ℚ)/10000
def lo (k : Bin) := 1+DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo k
abbrev hi := DiskCovering.N24.Lower.B15.Circle.RadiusPrice.hi
abbrev coarse := DiskCovering.N24.Lower.B15.Circle.RadiusPrice.coarse
def slope (m : Trial) (v : Idx) (s : Fin 6 → ℚ) (i : Fin 6) : ℚ :=
  ∑ p : PairId,
    let l := (ends p).1
    let r := (ends p).2
    (if i=l then weight m p*(s l-co v p*s r) else 0)+
    (if i=r then weight m p*(s r-co v p*s l) else 0)
def deviation (s : ℚ) := max (s-3) (4-s)
def loss (m : Trial) (v : Idx) (s : Fin 6→ℚ) :=
  2*∑ p,weight m p*(max 0 (|co v p|-1)*deviation (s (ends p).1)*deviation (s (ends p).2))
def cost (q h : ℚ) (k : Bin) := 2*h*(if 0≤h then lo k else 4)-q*hi k
def minPay (q h : ℚ) := DiskCovering.N24.Lower.B15.Circle.RadiusPrice.minPay q h + 2*h
def need (_ : Trial) : ℚ := 1-9*Radial.SevenGapData.cap
def score (m : Trial) (v : Idx) (s : Fin 6 → ℚ) :=
  (∑ i : Fin 6,
    let h := slope m v s i
    minPay (price m) h-h*s i)-loss m v s+price m*need m
def margin (m : Trial) (v : Idx) := DiskCovering.N24.Lower.B15.Circle.SixEnvelope.lower m 5 (DiskCovering.N24.Lower.B15.Circle.CountEnvelope.counts v)
def test (m : Trial) (v : Idx) :=
  let s:=reference m v
  decide (0≤price m ∧ (∀ i, 3≤s i ∧ s i≤4) ∧ 1+(margin m v:ℚ)/100000≤score m v s)

private theorem getD_ofFn {α : Type*} {n : Nat} (f : Fin n → α) (k : Fin n) (d : α) :
    (Array.ofFn f).getD k.val d = f k := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [k.isLt]

private theorem sum_fin_tail_step {n : Nat} (f : Fin n → ℚ) {r : Nat} (hr : r + 1 ≤ n) :
    (∑ i : Fin n, if n - (r + 1) ≤ i.val then f i else 0) =
      f ⟨n - (r + 1), by omega⟩ + ∑ i : Fin n, if n - r ≤ i.val then f i else 0 := by
  let i0 : Fin n := ⟨n - (r + 1), by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hhead : (if n - (r + 1) ≤ i0.val then f i0 else 0) = f i0 := by simp [i0]
  rw [hhead]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hzero : (if n - r ≤ i0.val then f i0 else 0) = 0 := by
    have hlt : ¬ (n - r ≤ i0.val) := by dsimp [i0]; omega
    simp [hlt]
  rw [hzero, zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  have hne : i.val ≠ n - (r + 1) := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
  have hiff : (n - (r + 1) ≤ i.val) ↔ (n - r ≤ i.val) := by omega
  simp [hiff]

private theorem sixCount_eq (p : PairId) (a b c d e : Fin 6) :
    sixCount (ends p).1.val (ends p).2.val a.val b.val c.val d.val e.val =
      count (tuple a b c d e) p := by
  have hins : ∀ x : Fin 6,
      ((ends p).1.val ≤ x.val && x.val < (ends p).2.val) = inside p x := by
    intro x
    unfold inside
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rfl
  unfold sixCount count Radial.SevenHessian.tally
  simp only [tuple, List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, hins]
  cases inside p a <;> cases inside p b <;> cases inside p c <;>
    cases inside p d <;> cases inside p e <;> rfl

private theorem countKey_eq (a b c d e : Fin 6) :
    (1 <<< (5 * a.val)) + (1 <<< (5 * b.val)) + (1 <<< (5 * c.val)) +
      (1 <<< (5 * d.val)) + (1 <<< (5 * e.val)) =
      ∑ p : Fin 6, DiskCovering.N24.Lower.B15.Circle.CountEnvelope.counts (tuple a b c d e) p * 32 ^ p.val := by
  have hpow : ∀ x : Nat, 1 <<< (5 * x) = 32 ^ x := by
    intro x
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul]
  have hsum :
      ∑ p : Fin 6, DiskCovering.N24.Lower.B15.Circle.CountEnvelope.counts (tuple a b c d e) p * 32 ^ p.val =
        ∑ t : Fin 5, 32 ^ (tuple a b c d e t).val := by
    have hinner : ∀ p : Fin 6,
        DiskCovering.N24.Lower.B15.Circle.CountEnvelope.counts (tuple a b c d e) p * 32 ^ p.val =
          ∑ t : Fin 5, if tuple a b c d e t = p then 32 ^ p.val else 0 := by
      intro p
      unfold DiskCovering.N24.Lower.B15.Circle.CountEnvelope.counts
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      split <;> simp
    simp_rw [hinner]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    simp
  rw [hsum, Fin.sum_univ_five]
  simp only [tuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hpow]

private theorem sixMargin_eq (m : Trial) (a b c d e : Fin 6) :
    sixMargin DiskCovering.N24.Lower.B15.Circle.SixEnvelope.table m.val a.val b.val c.val d.val e.val =
      margin m (tuple a b c d e) := by
  unfold sixMargin margin DiskCovering.N24.Lower.B15.Circle.SixEnvelope.lower
  dsimp only
  have hkey :
      (m.val * 32 + 5) * 1073741824 +
          ((1 <<< (5 * a.val)) + (1 <<< (5 * b.val)) + (1 <<< (5 * c.val)) +
            (1 <<< (5 * d.val)) + (1 <<< (5 * e.val))) =
        (m.val * 32 + 5) * 32 ^ 6 +
          ∑ p : Fin 6, DiskCovering.N24.Lower.B15.Circle.CountEnvelope.counts (tuple a b c d e) p * 32 ^ p.val := by
    rw [← countKey_eq a b c d e]
    norm_num
  rw [hkey]
  have hstrict := strict_sorted_of_adj DiskCovering.N24.Lower.B15.Circle.SixEnvelope.table 200000 envTable_strict_adj
  rw [sixEnvBinSearch_eq_binSearch DiskCovering.N24.Lower.B15.Circle.SixEnvelope.table _ hstrict envTable_size_lt]
  rfl

private theorem sixDev_eq (s : ℚ) : sixDev s = deviation s := by
  unfold sixDev deviation
  exact ratMax_eq (s - 3) (4 - s)

private theorem sixSlope_go_eq (wArr coArr sArr : Array Rat) (wF coF : PairId → ℚ) (sF : Fin 6 → ℚ)
    (hw : ∀ p : PairId, wArr.getD p.val 0 = wF p)
    (hco : ∀ p : PairId, coArr.getD p.val 0 = coF p)
    (hs : ∀ j : Fin 6, sArr.getD j.val 0 = sF j)
    (i : Fin 6) :
    ∀ r ≤ 15, ∀ acc : ℚ,
      sixSlope.go sixPairEnds wArr coArr sArr i.val r acc =
        acc + ∑ p : PairId, if 15 - r ≤ p.val then
          (if i = (ends p).1 then wF p * (sF (ends p).1 - coF p * sF (ends p).2) else 0) +
          (if i = (ends p).2 then wF p * (sF (ends p).2 - coF p * sF (ends p).1) else 0)
        else 0 := by
  intro r hr
  induction r with
  | zero =>
      intro acc
      unfold sixSlope.go
      have h0 : ∀ p : PairId, ¬ (15 - 0 ≤ p.val) := fun p => by omega
      simp [h0]
  | succ r ih =>
      intro acc
      unfold sixSlope.go
      dsimp only
      rw [ih (by omega), sum_fin_tail_step _ hr]
      let p0 : PairId := ⟨15 - (r + 1), by omega⟩
      have hpe : sixPairEnds.getD (15 - (r + 1)) (0, 0) = ((ends p0).1.val, (ends p0).2.val) :=
        getD_ofFn (n := 15) (fun p => ((ends p).1.val, (ends p).2.val)) p0 (0, 0)
      have hw0 : wArr.getD (15 - (r + 1)) 0 = wF p0 := hw p0
      have hco0 : coArr.getD (15 - (r + 1)) 0 = coF p0 := hco p0
      rw [hpe, hw0, hco0, hs (ends p0).1, hs (ends p0).2]
      have hbeq1 : (i.val == (ends p0).1.val) = decide (i = (ends p0).1) := by
        apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff]
      have hbeq2 : (i.val == (ends p0).2.val) = decide (i = (ends p0).2) := by
        apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff]
      rw [hbeq1, hbeq2]
      simp only [decide_eq_true_eq]
      ring

private theorem sixSlope_eq (m : Trial) (v : Idx) (wArr coArr sArr : Array Rat) (sF : Fin 6 → ℚ)
    (hw : ∀ p : PairId, wArr.getD p.val 0 = weight m p)
    (hco : ∀ p : PairId, coArr.getD p.val 0 = co v p)
    (hs : ∀ j : Fin 6, sArr.getD j.val 0 = sF j)
    (i : Fin 6) :
    sixSlope sixPairEnds wArr coArr sArr i.val = slope m v sF i := by
  unfold sixSlope slope
  rw [sixSlope_go_eq wArr coArr sArr (weight m) (co v) sF hw hco hs i 15 (le_refl _) 0]
  simp

private theorem sixLoss_go_eq (wArr coArr sArr : Array Rat) (wF coF : PairId → ℚ) (sF : Fin 6 → ℚ)
    (hw : ∀ p : PairId, wArr.getD p.val 0 = wF p)
    (hco : ∀ p : PairId, coArr.getD p.val 0 = coF p)
    (hs : ∀ j : Fin 6, sArr.getD j.val 0 = sF j) :
    ∀ r ≤ 15, ∀ acc : ℚ,
      sixLoss.go sixPairEnds wArr coArr sArr r acc =
        2 * (acc + ∑ p : PairId, if 15 - r ≤ p.val then
          wF p * (max 0 (|coF p| - 1) * deviation (sF (ends p).1) * deviation (sF (ends p).2))
        else 0) := by
  intro r hr
  induction r with
  | zero =>
      intro acc
      unfold sixLoss.go
      have h0 : ∀ p : PairId, ¬ (15 - 0 ≤ p.val) := fun p => by omega
      simp [h0]
  | succ r ih =>
      intro acc
      unfold sixLoss.go
      dsimp only
      rw [ih (by omega), sum_fin_tail_step _ hr]
      let p0 : PairId := ⟨15 - (r + 1), by omega⟩
      have hpe : sixPairEnds.getD (15 - (r + 1)) (0, 0) = ((ends p0).1.val, (ends p0).2.val) :=
        getD_ofFn (n := 15) (fun p => ((ends p).1.val, (ends p).2.val)) p0 (0, 0)
      have hw0 : wArr.getD (15 - (r + 1)) 0 = wF p0 := hw p0
      have hco0 : coArr.getD (15 - (r + 1)) 0 = coF p0 := hco p0
      rw [hpe, hw0, hco0, hs (ends p0).1, hs (ends p0).2,
        ratAbs_eq, ratMax_eq, sixDev_eq, sixDev_eq]
      ring

private theorem sixLoss_eq (m : Trial) (v : Idx) (wArr coArr sArr : Array Rat) (sF : Fin 6 → ℚ)
    (hw : ∀ p : PairId, wArr.getD p.val 0 = weight m p)
    (hco : ∀ p : PairId, coArr.getD p.val 0 = co v p)
    (hs : ∀ j : Fin 6, sArr.getD j.val 0 = sF j) :
    sixLoss sixPairEnds wArr coArr sArr = loss m v sF := by
  unfold sixLoss loss
  rw [sixLoss_go_eq wArr coArr sArr (weight m) (co v) sF hw hco hs 15 (le_refl _) 0]
  simp

private theorem sixScore_go_eq (m : Trial) (v : Idx) (wArr coArr sArr : Array Rat) (sF : Fin 6 → ℚ)
    (hw : ∀ p : PairId, wArr.getD p.val 0 = weight m p)
    (hco : ∀ p : PairId, coArr.getD p.val 0 = co v p)
    (hs : ∀ j : Fin 6, sArr.getD j.val 0 = sF j) :
    ∀ r ≤ 6, ∀ acc : ℚ,
      sixScore.go loTable hiTable sixPairEnds wArr coArr sArr (price m) (need m) r acc =
        (acc + ∑ i : Fin 6, if 6 - r ≤ i.val then
          minPay (price m) (slope m v sF i) - slope m v sF i * sF i
        else 0) - loss m v sF + price m * need m := by
  intro r hr
  induction r with
  | zero =>
      intro acc
      unfold sixScore.go
      have h0 : ∀ i : Fin 6, ¬ (6 - 0 ≤ i.val) := fun i => by omega
      simp [h0, sixLoss_eq m v wArr coArr sArr sF hw hco hs]
  | succ r ih =>
      intro acc
      unfold sixScore.go
      dsimp only
      rw [ih (by omega), sum_fin_tail_step _ hr]
      let i0 : Fin 6 := ⟨6 - (r + 1), by omega⟩
      have hsl : sixSlope sixPairEnds wArr coArr sArr (6 - (r + 1)) = slope m v sF i0 :=
        sixSlope_eq m v wArr coArr sArr sF hw hco hs i0
      have hs0 : sArr.getD (6 - (r + 1)) 0 = sF i0 := hs i0
      rw [hsl, radMinPay_eq, hs0]
      unfold minPay
      ring

private theorem sixScore_eq (m : Trial) (v : Idx) (wArr coArr sArr : Array Rat) (sF : Fin 6 → ℚ)
    (hw : ∀ p : PairId, wArr.getD p.val 0 = weight m p)
    (hco : ∀ p : PairId, coArr.getD p.val 0 = co v p)
    (hs : ∀ j : Fin 6, sArr.getD j.val 0 = sF j) :
    sixScore loTable hiTable sixPairEnds wArr coArr sArr (price m) (need m) =
      score m v sF := by
  unfold sixScore score
  rw [sixScore_go_eq m v wArr coArr sArr sF hw hco hs 6 (le_refl _) 0]
  simp

private theorem sixCheckBounds_go_iff (sArr : Array Rat) (sF : Fin 6 → ℚ)
    (hs : ∀ j : Fin 6, sArr.getD j.val 0 = sF j) :
    ∀ r ≤ 6, sixCheckBounds.go sArr r = true ↔
      ∀ i : Fin 6, 6 - r ≤ i.val → 3 ≤ sF i ∧ sF i ≤ 4 := by
  intro r hr
  induction r with
  | zero =>
      simp only [sixCheckBounds.go, Nat.sub_zero, true_iff]
      intro i hi; omega
  | succ r ih =>
      unfold sixCheckBounds.go
      dsimp only
      let i0 : Fin 6 := ⟨6 - (r + 1), by omega⟩
      have hs0 : sArr.getD (6 - (r + 1)) 0 = sF i0 := hs i0
      rw [hs0, Bool.and_eq_true, Bool.and_eq_true, ratLe_eq, ratLe_eq,
        decide_eq_true_eq, decide_eq_true_eq, ih (by omega)]
      constructor
      · rintro ⟨⟨h3, h4⟩, htail⟩ i hi
        by_cases heq : i.val = 6 - (r + 1)
        · have hiEq : i = i0 := Fin.ext heq
          rw [hiEq]; exact ⟨h3, h4⟩
        · exact htail i (by omega)
      · intro hall
        exact ⟨hall i0 (le_refl _), fun i hi => hall i (by omega)⟩

private theorem sixEvalTuple_sound (m : Trial) (wArr : Array Rat)
    (hw : ∀ p : PairId, wArr.getD p.val 0 = weight m p)
    (a b c d e : Fin 6)
    (h : sixEvalTuple loTable hiTable sixPairEnds
      DiskCovering.N24.Lower.B15.Circle.SixPriceData.seeds DiskCovering.N24.Lower.B15.Circle.SixPriceData.chords DiskCovering.N24.Lower.B15.Circle.SixEnvelope.table
      (Rat.ofInt (Int.ofNat (2 * coeffScale))) (1 - 9 * Radial.SevenGapData.cap)
      (price m) wArr m.val a.val b.val c.val d.val e.val = true) :
    test m (tuple a b c d e) = true := by
  unfold sixEvalTuple at h
  dsimp only at h
  set v : Idx := tuple a b c d e
  have hrk : rank5 a.val b.val c.val d.val e.val =
      ∑ t : Fin 5, ((v t).val + t.val).choose (t.val + 1) := by
    rw [rank5_eq, Fin.sum_univ_five]
    simp only [v, tuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero]
    rfl
  let sArr : Array Rat := Array.ofFn (n := 6) fun j =>
    Rat.ofInt (DiskCovering.N24.Lower.B15.Circle.SixPriceData.seeds.getD (6 * (252 * m.val + rank5 a.val b.val c.val d.val e.val) + j.val) 0) /
      Rat.ofInt 10000
  have hsArr : ∀ j : Fin 6, sArr.getD j.val 0 = reference m v j := by
    intro j
    rw [getD_ofFn (n := 6) _ j 0]
    unfold reference
    dsimp only
    rw [← hrk, Rat.ofInt_eq_cast, Rat.ofInt_eq_cast]
    norm_num
  let coArr : Array Rat := Array.ofFn (n := 15) fun p =>
    let lr := sixPairEnds.getD p.val (0, 0)
    let cnt := sixCount lr.1 lr.2 a.val b.val c.val d.val e.val
    let ch := DiskCovering.N24.Lower.B15.Circle.SixPriceData.chords.getD (6 * (lr.2 - lr.1 - 1) + cnt) 0
    1 - Rat.ofInt ch / Rat.ofInt (Int.ofNat (2 * coeffScale))
  have hcoArr : ∀ p : PairId, coArr.getD p.val 0 = co v p := by
    intro p
    rw [getD_ofFn (n := 15) _ p 0]
    have hpe : sixPairEnds.getD p.val (0, 0) = ((ends p).1.val, (ends p).2.val) :=
      getD_ofFn (n := 15) (fun p => ((ends p).1.val, (ends p).2.val)) p (0, 0)
    dsimp only
    rw [hpe, sixCount_eq p a b c d e]
    unfold co chord distance
    rw [Rat.ofInt_eq_cast, Rat.ofInt_eq_cast, Int.ofNat_eq_natCast]
    push_cast
    rfl
  have hsc : sixScore loTable hiTable sixPairEnds wArr coArr sArr (price m) (need m) =
      score m v (reference m v) :=
    sixScore_eq m v wArr coArr sArr (reference m v) hw hcoArr hsArr
  have hneed : (1 - 9 * Radial.SevenGapData.cap : ℚ) = need m := rfl
  simp only [Bool.and_eq_true, ratLe_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨hq, hbd⟩, hscore⟩
  have hbd' : ∀ i : Fin 6, 3 ≤ reference m v i ∧ reference m v i ≤ 4 := by
    unfold sixCheckBounds at hbd
    exact fun i => ((sixCheckBounds_go_iff sArr (reference m v) hsArr 6 (le_refl _)).mp hbd) i (Nat.zero_le _)
  rw [sixMargin_eq m a b c d e, hneed, hsc, Rat.ofInt_eq_cast, Rat.ofInt_eq_cast] at hscore
  unfold test
  apply decide_eq_true
  refine ⟨hq, hbd', ?_⟩
  simpa only [Int.cast_ofNat] using hscore

private theorem sixCheckTrial_goE_sound (m : Trial) (wArr : Array Rat)
    (hw : ∀ p : PairId, wArr.getD p.val 0 = weight m p)
    (a b c d : Fin 6) :
    ∀ r ≤ 6,
      sixCheckTrial.goE loTable hiTable sixPairEnds
        DiskCovering.N24.Lower.B15.Circle.SixPriceData.seeds DiskCovering.N24.Lower.B15.Circle.SixPriceData.chords DiskCovering.N24.Lower.B15.Circle.SixEnvelope.table
        (Rat.ofInt (Int.ofNat (2 * coeffScale))) (1 - 9 * Radial.SevenGapData.cap)
        m.val (price m) wArr a.val b.val c.val d.val r = true →
      ∀ e : Fin 6, 6 - r ≤ e.val → d ≤ e → test m (tuple a b c d e) = true := by
  intro r hr
  induction r with
  | zero => intro _ e he _; omega
  | succ r ih =>
      intro h e he hde
      unfold sixCheckTrial.goE at h
      dsimp only at h
      rw [Bool.and_eq_true] at h
      by_cases heq : e.val = 6 - (r + 1)
      · have hle : d.val ≤ 6 - (r + 1) := by have := Fin.le_iff_val_le_val.mp hde; omega
        have h1 := h.1
        simp only [hle, ↓reduceIte] at h1
        have heEq : e = ⟨6 - (r + 1), by omega⟩ := Fin.ext heq
        rw [heEq]
        exact sixEvalTuple_sound m wArr hw a b c d ⟨6 - (r + 1), by omega⟩ h1
      · exact ih (by omega) h.2 e (by omega) hde

private theorem sixCheckTrial_goD_sound (m : Trial) (wArr : Array Rat)
    (hw : ∀ p : PairId, wArr.getD p.val 0 = weight m p)
    (a b c : Fin 6) :
    ∀ r ≤ 6,
      sixCheckTrial.goD loTable hiTable sixPairEnds
        DiskCovering.N24.Lower.B15.Circle.SixPriceData.seeds DiskCovering.N24.Lower.B15.Circle.SixPriceData.chords DiskCovering.N24.Lower.B15.Circle.SixEnvelope.table
        (Rat.ofInt (Int.ofNat (2 * coeffScale))) (1 - 9 * Radial.SevenGapData.cap)
        m.val (price m) wArr a.val b.val c.val r = true →
      ∀ d e : Fin 6, 6 - r ≤ d.val → c ≤ d → d ≤ e → test m (tuple a b c d e) = true := by
  intro r hr
  induction r with
  | zero => intro _ d _ hd _ _; omega
  | succ r ih =>
      intro h d e hd hcd hde
      unfold sixCheckTrial.goD at h
      dsimp only at h
      rw [Bool.and_eq_true] at h
      by_cases heq : d.val = 6 - (r + 1)
      · have hle : c.val ≤ 6 - (r + 1) := by have := Fin.le_iff_val_le_val.mp hcd; omega
        have h1 := h.1
        simp only [hle, ↓reduceIte] at h1
        have hdEq : d = ⟨6 - (r + 1), by omega⟩ := Fin.ext heq
        rw [hdEq] at hde ⊢
        exact sixCheckTrial_goE_sound m wArr hw a b c ⟨6 - (r + 1), by omega⟩ 6 (le_refl _) h1 e
          (Nat.zero_le _) hde
      · exact ih (by omega) h.2 d e (by omega) hcd hde

private theorem sixCheckTrial_goC_sound (m : Trial) (wArr : Array Rat)
    (hw : ∀ p : PairId, wArr.getD p.val 0 = weight m p)
    (a b : Fin 6) :
    ∀ r ≤ 6,
      sixCheckTrial.goC loTable hiTable sixPairEnds
        DiskCovering.N24.Lower.B15.Circle.SixPriceData.seeds DiskCovering.N24.Lower.B15.Circle.SixPriceData.chords DiskCovering.N24.Lower.B15.Circle.SixEnvelope.table
        (Rat.ofInt (Int.ofNat (2 * coeffScale))) (1 - 9 * Radial.SevenGapData.cap)
        m.val (price m) wArr a.val b.val r = true →
      ∀ c d e : Fin 6, 6 - r ≤ c.val → b ≤ c → c ≤ d → d ≤ e → test m (tuple a b c d e) = true := by
  intro r hr
  induction r with
  | zero => intro _ c _ _ hc _ _ _; omega
  | succ r ih =>
      intro h c d e hc hbc hcd hde
      unfold sixCheckTrial.goC at h
      dsimp only at h
      rw [Bool.and_eq_true] at h
      by_cases heq : c.val = 6 - (r + 1)
      · have hle : b.val ≤ 6 - (r + 1) := by have := Fin.le_iff_val_le_val.mp hbc; omega
        have h1 := h.1
        simp only [hle, ↓reduceIte] at h1
        have hcEq : c = ⟨6 - (r + 1), by omega⟩ := Fin.ext heq
        rw [hcEq] at hcd ⊢
        exact sixCheckTrial_goD_sound m wArr hw a b ⟨6 - (r + 1), by omega⟩ 6 (le_refl _) h1 d e
          (Nat.zero_le _) hcd hde
      · exact ih (by omega) h.2 c d e (by omega) hbc hcd hde

private theorem sixCheckTrial_goB_sound (m : Trial) (wArr : Array Rat)
    (hw : ∀ p : PairId, wArr.getD p.val 0 = weight m p)
    (a : Fin 6) :
    ∀ r ≤ 6,
      sixCheckTrial.goB loTable hiTable sixPairEnds
        DiskCovering.N24.Lower.B15.Circle.SixPriceData.seeds DiskCovering.N24.Lower.B15.Circle.SixPriceData.chords DiskCovering.N24.Lower.B15.Circle.SixEnvelope.table
        (Rat.ofInt (Int.ofNat (2 * coeffScale))) (1 - 9 * Radial.SevenGapData.cap)
        m.val (price m) wArr a.val r = true →
      ∀ b c d e : Fin 6, 6 - r ≤ b.val → a ≤ b → b ≤ c → c ≤ d → d ≤ e →
        test m (tuple a b c d e) = true := by
  intro r hr
  induction r with
  | zero => intro _ b _ _ _ hb _ _ _ _; omega
  | succ r ih =>
      intro h b c d e hb hab hbc hcd hde
      unfold sixCheckTrial.goB at h
      dsimp only at h
      rw [Bool.and_eq_true] at h
      by_cases heq : b.val = 6 - (r + 1)
      · have hle : a.val ≤ 6 - (r + 1) := by have := Fin.le_iff_val_le_val.mp hab; omega
        have h1 := h.1
        simp only [hle, ↓reduceIte] at h1
        have hbEq : b = ⟨6 - (r + 1), by omega⟩ := Fin.ext heq
        rw [hbEq] at hbc ⊢
        exact sixCheckTrial_goC_sound m wArr hw a ⟨6 - (r + 1), by omega⟩ 6 (le_refl _) h1 c d e
          (Nat.zero_le _) hbc hcd hde
      · exact ih (by omega) h.2 b c d e (by omega) hab hbc hcd hde

private theorem sixCheckTrial_goA_sound (m : Trial) (wArr : Array Rat)
    (hw : ∀ p : PairId, wArr.getD p.val 0 = weight m p) :
    ∀ r ≤ 6,
      sixCheckTrial.goA loTable hiTable sixPairEnds
        DiskCovering.N24.Lower.B15.Circle.SixPriceData.seeds DiskCovering.N24.Lower.B15.Circle.SixPriceData.chords DiskCovering.N24.Lower.B15.Circle.SixEnvelope.table
        (Rat.ofInt (Int.ofNat (2 * coeffScale))) (1 - 9 * Radial.SevenGapData.cap)
        m.val (price m) wArr r = true →
      ∀ a b c d e : Fin 6, 6 - r ≤ a.val → a ≤ b → b ≤ c → c ≤ d → d ≤ e →
        test m (tuple a b c d e) = true := by
  intro r hr
  induction r with
  | zero => intro _ a _ _ _ _ ha _ _ _ _; omega
  | succ r ih =>
      intro h a b c d e ha hab hbc hcd hde
      unfold sixCheckTrial.goA at h
      dsimp only at h
      rw [Bool.and_eq_true] at h
      by_cases heq : a.val = 6 - (r + 1)
      · have haEq : a = ⟨6 - (r + 1), by omega⟩ := Fin.ext heq
        rw [haEq] at hab ⊢
        exact sixCheckTrial_goB_sound m wArr hw ⟨6 - (r + 1), by omega⟩ 6 (le_refl _) h.1 b c d e
          (Nat.zero_le _) hab hbc hcd hde
      · exact ih (by omega) h.2 a b c d e (by omega) hab hbc hcd hde

private theorem sixCheckTrial_sound (m : Trial)
    (h : sixCheckTrial loTable hiTable sixPairEnds
      DiskCovering.N24.Lower.B15.Circle.SixPriceData.registry DiskCovering.N24.Lower.B15.Circle.SixPriceData.seeds DiskCovering.N24.Lower.B15.Circle.SixPriceData.chords
      DiskCovering.N24.Lower.B15.Circle.SixEnvelope.table DiskCovering.N24.Lower.B15.Circle.SixGuardData.words
      (Rat.ofInt (Int.ofNat massScale))
      (Rat.ofInt (Int.ofNat (2 * coeffScale)))
      (1 - 9 * Radial.SevenGapData.cap) m.val = true) :
    ∀ a b c d e : Fin 6, a ≤ b → b ≤ c → c ≤ d → d ≤ e →
      test m (tuple a b c d e) = true := by
  unfold sixCheckTrial at h
  dsimp only at h
  have hq : Rat.ofInt (DiskCovering.N24.Lower.B15.Circle.SixPriceData.registry.getD (3 * m.val + 1) 0) /
      Rat.ofInt (DiskCovering.N24.Lower.B15.Circle.SixPriceData.registry.getD (3 * m.val + 2) 0) = price m := by
    unfold price
    rw [Rat.ofInt_eq_cast, Rat.ofInt_eq_cast]
  let wArr : Array Rat := Array.ofFn (n := 15) fun p =>
    Rat.ofInt (Int.ofNat (DiskCovering.N24.Lower.B15.Circle.SixGuardData.words.getD (72 * ((DiskCovering.N24.Lower.B15.Circle.SixPriceData.registry.getD (3 * m.val) 0).toNat % 37) + 57 + p.val) 0).toNat) /
      Rat.ofInt (Int.ofNat massScale)
  have hwArr : ∀ p : PairId, wArr.getD p.val 0 = weight m p := by
    intro p
    rw [getD_ofFn (n := 15) _ p 0]
    unfold weight stiff value mark
    rw [Rat.ofInt_eq_cast, Rat.ofInt_eq_cast]
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.add_assoc]
  rw [hq] at h
  intro a b c d e hab hbc hcd hde
  exact sixCheckTrial_goA_sound m wArr hwArr 6 (le_refl _) h a b c d e (Nat.zero_le _) hab hbc hcd hde

private theorem sixPriceCheckAll_go_sound :
    ∀ r ≤ 37,
      sixPriceCheckAll.go loTable hiTable sixPairEnds
        DiskCovering.N24.Lower.B15.Circle.SixPriceData.registry DiskCovering.N24.Lower.B15.Circle.SixPriceData.seeds DiskCovering.N24.Lower.B15.Circle.SixPriceData.chords
        DiskCovering.N24.Lower.B15.Circle.SixEnvelope.table DiskCovering.N24.Lower.B15.Circle.SixGuardData.words
        (Rat.ofInt (Int.ofNat massScale))
        (Rat.ofInt (Int.ofNat (2 * coeffScale)))
        (1 - 9 * Radial.SevenGapData.cap) r = true →
      ∀ m : Trial, 37 - r ≤ m.val →
        ∀ a b c d e : Fin 6, a ≤ b → b ≤ c → c ≤ d → d ≤ e →
          test m (tuple a b c d e) = true := by
  intro r hr
  induction r with
  | zero => intro _ m hm; omega
  | succ r ih =>
      intro h m hm a b c d e hab hbc hcd hde
      unfold sixPriceCheckAll.go at h
      dsimp only at h
      rw [Bool.and_eq_true] at h
      by_cases heq : m.val = 37 - (r + 1)
      · have hmEq : m = ⟨37 - (r + 1), by omega⟩ := Fin.ext heq
        rw [hmEq]
        exact sixCheckTrial_sound ⟨37 - (r + 1), by omega⟩ h.1 a b c d e hab hbc hcd hde
      · exact ih (by omega) h.2 m (by omega) a b c d e hab hbc hcd hde

private theorem sorted_cases : ∀ (m : Trial) (a b c d e : Fin 6),
    a ≤ b → b ≤ c → c ≤ d → d ≤ e → test m (tuple a b c d e) = true :=
  fun m => sixPriceCheckAll_go_sound 37 (le_refl _) sixPriceCheckAll_native m (Nat.zero_le _)

theorem priced (m : Trial) (v : Idx) : ∃ s : Fin 6 → ℚ, 0≤price m ∧
    (∀ i,3≤s i ∧ s i≤4) ∧ 1+(margin m v:ℚ)/100000≤score m v s := by
  obtain ⟨ab,bc,cd,de⟩:=sorted_order v
  have tr:=sorted_cases m _ _ _ _ _ ab bc cd de
  have eq : tuple (sorted v 0) (sorted v 1) (sorted v 2) (sorted v 3) (sorted v 4)=sorted v := by
    funext k; fin_cases k <;> rfl
  rw [eq] at tr
  have tallyEq (w : Idx) (p : PairId) :
      count w p=((List.ofFn w).filter (inside p)).length := by
    have eq : ![w 0,w 1,w 2,w 3,w 4]=w := by funext t; fin_cases t <;> rfl
    rw [←eq]
    simp only [count,Radial.SevenHessian.tally,List.ofFn_succ,List.ofFn_zero,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_succ]
    cases h0 : inside p (w 0) <;> cases h1 : inside p (w 1) <;> cases h2 : inside p (w 2) <;>
      cases h3 : inside p (w 3) <;> cases h4 : inside p (w 4) <;> simp [h0,h1,h2,h3,h4]
  have cn : count (sorted v)=count v := by
    funext p; rw [tallyEq,tallyEq]; exact ((sorted_perm v).filter _).length_eq.symm
  have hs : DiskCovering.N24.Lower.B15.Circle.CountEnvelope.counts (sorted v)=DiskCovering.N24.Lower.B15.Circle.CountEnvelope.counts v := by
    funext p
    let f := fun q : Fin 6 => if q=p then 1 else (0:ℕ)
    have eq:=((sorted_perm v).map f).sum_eq.symm
    simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, DiskCovering.N24.Lower.B15.Circle.CountEnvelope.counts, f] using eq
  refine ⟨reference m (sorted v),?_⟩
  simpa only [test,decide_eq_true_eq,score,loss,slope,co,cn,margin,hs] using tr

theorem minPay_le (q h : ℚ) (k : Bin) : minPay q h≤cost q h k := by
  have hc : cost q h k = DiskCovering.N24.Lower.B15.Circle.RadiusPrice.cost q h k + 2 * h := by
    unfold cost DiskCovering.N24.Lower.B15.Circle.RadiusPrice.cost lo
    split_ifs <;> ring
  rw [minPay, hc]
  exact add_le_add (DiskCovering.N24.Lower.B15.Circle.RadiusPrice.minPay_le q h k) le_rfl

structure Domain (x r a : Fin 6 → ℝ) (dist : PairId → ℝ) : Prop where
  nonneg : ∀ j,0≤x j
  total : ∑ j,x j=1
  bounds : ∀ j,3≤r j ∧ r j≤4
  bins : ∀ j,∃ k : Radial.DirectPrice.Bin,1+(Radial.DirectPrice.tmin k:ℝ)≤r j ∧ a j≤(Radial.DirectPrice.high k:ℝ)
  resource : 1-9*(Radial.SevenGapData.cap:ℝ)≤∑ j,a j
  metric : ∀ p,dist p=(r (ends p).1-r (ends p).2)^2+r (ends p).1*r (ends p).2*(2*(1-mode x p))

def quad (m : Trial) (v : Idx) (r : Fin 6 → ℝ) : ℝ :=
  ∑ p, (weight m p:ℝ)*((r (ends p).1)^2+(r (ends p).2)^2-
    2*(co v p:ℝ)*r (ends p).1*r (ends p).2)

private theorem weight_nn (m : Trial) (p : PairId) : 0≤(weight m p:ℝ) := by
  have h : 0≤weight m p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast h

theorem slope_work (m : Trial) (v : Idx) (s : Fin 6 → ℚ) (y : Fin 6 → ℝ) :
    ∑ i,(slope m v s i:ℝ)*y i = ∑ p,(weight m p:ℝ)*
      (((s (ends p).1:ℝ)-(co v p:ℝ)*s (ends p).2)*y (ends p).1+
       ((s (ends p).2:ℝ)-(co v p:ℝ)*s (ends p).1)*y (ends p).2) := by
  let f := fun p => (weight m p:ℝ)*((s (ends p).1:ℝ)-(co v p:ℝ)*s (ends p).2)
  let g := fun p => (weight m p:ℝ)*((s (ends p).2:ℝ)-(co v p:ℝ)*s (ends p).1)
  have h (i) : (slope m v s i:ℝ)= ∑ p, ((if i = (ends p).1 then f p else 0) + (if i = (ends p).2 then g p else 0)) := by
    unfold slope
    rw [Rat.cast_sum]
    apply Finset.sum_congr rfl; intro p _
    simp only [Rat.cast_add, apply_ite, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul, f, g]
    by_cases right : i = (ends p).2 <;> simp [right]
  simp_rw [h]
  rw [Radial.DirectPrice.gather]
  apply Finset.sum_congr rfl; intro p _; dsimp [f,g]; ring

private theorem tangent_bound {x y a b t : ℝ} (hx : 3≤x ∧ x≤4) (hy : 3≤y ∧ y≤4)
    (_ha : 3≤a ∧ a≤4) (_hb : 3≤b ∧ b≤4) :
    2*((a-t*b)*x+(b-t*a)*y)-((a-t*b)*a+(b-t*a)*b)-
      2*(max 0 (|t|-1)*max (a-3) (4-a)*max (b-3) (4-b)) ≤ x^2+y^2-2*t*x*y := by
  let u:=x-a
  let v:=y-b
  let e:=max 0 (|t|-1)
  have dist {r s : ℝ} (hr : 3≤r ∧ r≤4) : |r-s|≤max (s-3) (4-s) :=
    abs_le.mpr ⟨by linarith [le_max_left (s-3) (4-s)],by linarith [le_max_right (s-3) (4-s)]⟩
  have da:=dist (s:=a) hx
  have db:=dist (s:=b) hy
  have mag : |u| * |v|≤max (a-3) (4-a)*max (b-3) (4-b) :=
    mul_le_mul da db (abs_nonneg _) ((abs_nonneg _).trans da)
  have en : 0≤e:=le_max_left _ _
  have cap : |t|≤1+e := by have q : |t|-1≤e:=le_max_right _ _;linarith
  have product := mul_le_mul_of_nonneg_right cap (mul_nonneg (abs_nonneg u) (abs_nonneg v))
  have term : t*u*v≤|t| * (|u| * |v|) := by simpa only [abs_mul,mul_assoc] using le_abs_self (t*u*v)
  have amgm : 2*(|u| * |v|)≤u^2+v^2 := by
    have q:=sq_nonneg (|u|-|v|)
    rw [sub_sq,sq_abs,sq_abs] at q;linarith
  have debit:=mul_le_mul_of_nonneg_left mag en
  have res : 0≤u^2+v^2-2*t*u*v+2*(e*max (a-3) (4-a)*max (b-3) (4-b)) := by
    nlinarith only [product,term,amgm,debit]
  dsimp only [u,v,e] at res
  nlinarith only [res]

theorem affine (m : Trial) (v : Idx) (s : Fin 6 → ℚ) (r : Fin 6 → ℝ)
    (hr : ∀ i,3≤r i ∧ r i≤4) (hs : ∀ i,3≤s i ∧ s i≤4) :
    2*(∑ i,(slope m v s i:ℝ)*r i)-(∑ i,(slope m v s i:ℝ)*s i)-(loss m v s:ℝ) ≤ quad m v r := by
  rw [slope_work,slope_work]
  unfold loss quad deviation
  push_cast [Rat.cast_max,Rat.cast_abs]
  simp only [Finset.mul_sum]
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro p _
  have hs' (j) : (3:ℝ)≤(s j:ℝ) ∧ (s j:ℝ)≤4 := by exact_mod_cast hs j
  have z:=tangent_bound (hr (ends p).1) (hr (ends p).2) (hs' (ends p).1) (hs' (ends p).2) (t:=(co v p:ℝ))
  nlinarith only [mul_le_mul_of_nonneg_left z (weight_nn m p)]

theorem accepted (m : Trial) (v : Idx) {x r a : Fin 6 → ℝ} {dist : PairId → ℝ} (F : Domain x r a dist) :
    1+(margin m v:ℝ)/100000 ≤ quad m v r := by
  obtain ⟨s,hq,hr,check⟩:=priced m v
  have price0 : (0:ℝ)≤price m := by exact_mod_cast hq
  have lower (i : Fin 6) :
      (minPay (price m) (slope m v s i):ℝ)≤
        2*(slope m v s i:ℝ)*r i-(price m:ℝ)*a i := by
    obtain ⟨k,hk,ha⟩:=F.bins i
    have t:=DiskCovering.N24.Lower.B15.Circle.RadiusPrice.grid k
    have a : a i≤(hi (coarse k):ℝ) := ha.trans (by exact_mod_cast t.2)
    have bottom : (DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo (coarse k) : ℝ) ≤ (Radial.DirectPrice.tmin k : ℝ) :=
      (Rat.cast_le (K := ℝ)).mpr t.1
    have raised : (lo (coarse k) : ℝ) ≤ 1 + (Radial.DirectPrice.tmin k : ℝ) := by
      unfold lo
      push_cast
      exact add_le_add le_rfl bottom
    have r : (lo (coarse k) : ℝ) ≤ r i := raised.trans hk
    have b : (minPay (price m) (slope m v s i):ℝ)≤(cost (price m) (slope m v s i) (coarse k):ℝ) := by
      exact_mod_cast minPay_le (price m) (slope m v s i) (coarse k)
    apply b.trans
    unfold cost
    by_cases hsign : 0≤slope m v s i
    · rw [ite_eq_left hsign]; push_cast
      have h0 : (0:ℝ)≤slope m v s i := by exact_mod_cast hsign
      exact sub_le_sub (mul_le_mul_of_nonneg_left r (by positivity)) (mul_le_mul_of_nonneg_left a price0)
    · rw [ite_eq_right hsign]; push_cast
      have h0 : (slope m v s i:ℝ)≤0 := by exact_mod_cast (le_of_not_ge hsign)
      exact sub_le_sub (mul_le_mul_of_nonpos_left (F.bounds i).2 (by linarith)) (mul_le_mul_of_nonneg_left a price0)
  have sumPay : (∑ i,(minPay (price m) (slope m v s i):ℝ))≤2*(∑ i,(slope m v s i:ℝ)*r i)-(price m:ℝ)*∑ i,a i := by
    simpa only [Finset.mul_sum,mul_assoc,Finset.sum_sub_distrib] using Finset.sum_le_sum (fun i _=>lower i)
  have af:=affine m v s r F.bounds hr
  have passed : (1:ℝ)+(margin m v:ℝ)/100000≤(score m v s:ℝ) := by exact_mod_cast check
  unfold score at passed
  push_cast at passed
  rw [Finset.sum_sub_distrib] at passed
  have res : (need m:ℝ)≤∑ i,a i := by simpa [need] using F.resource
  linarith [mul_le_mul_of_nonneg_left res price0]

theorem mean_lower (m : Trial) {x r a : Fin 6 → ℝ} {dist : PairId → ℝ} (F : Domain x r a dist) :
    1+1/100000 ≤ ∑ p,(weight m p:ℝ)*dist p := by
  
  let gap := fun i j k l n : Fin 6 => (margin m (tuple i j k l n):ℝ)
  have hgap := DiskCovering.N24.Lower.B15.Circle.SixEnvelope.positive m x F.nonneg F.total
  rw [Radial.DirectPrice.expect_five] at hgap
  change 1 ≤ average5 x gap at hgap
  have base:=average5_mono x F.nonneg (fun i j k l n => (1:ℝ)+(1/100000)*gap i j k l n)
    (fun i j k l n=>quad m (tuple i j k l n) r)
    (fun i j k l n => by
      have h := accepted m (tuple i j k l n) F
      simpa only [gap, div_eq_mul_inv, one_mul, mul_comm] using h)
  rw [average5_add,average5_const _ F.total,average5_smul] at base
  refine (show (1:ℝ)+1/100000 ≤ average5 x (fun i j k l n=>quad m (tuple i j k l n) r)
    by linarith only [hgap,base]).trans ?_
  unfold quad
  rw [average5_sum]
  apply Finset.sum_le_sum; intro p _
  rw [average5_smul,F.metric]
  apply mul_le_mul_of_nonneg_left _ (weight_nn m p)
  let l:=r (ends p).1
  let right:=r (ends p).2
  let coeF := fun i j k b n : Fin 6=>(chord p (count (tuple i j k b n) p):ℝ)/coeffScale
  have ar (i j k b n : Fin 6) : l^2+right^2-2*(co (tuple i j k b n) p:ℝ)*l*right=
      (l-right)^2+(l*right)*coeF i j k b n := by
    dsimp [coeF,co]
    push_cast
    norm_num [coeffScale]; ring
  change average5 x (fun i j k b n=>l^2+right^2-2*(co (tuple i j k b n) p:ℝ)*l*right)≤_
  simp_rw [ar]
  rw [average5_add,average5_const _ F.total,average5_smul]
  have lo := chord_lower x F.nonneg F.total p
  have hn : 0≤l*right := mul_nonneg (by have := (F.bounds (ends p).1).1; dsimp [l]; linarith)
    (by have := (F.bounds (ends p).2).1; dsimp [right]; linarith)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left lo hn)

end
end DiskCovering.N24.Lower.B15.Circle.SixPrice
