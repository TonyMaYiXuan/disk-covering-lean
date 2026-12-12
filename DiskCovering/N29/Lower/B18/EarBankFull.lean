module

public import DiskCovering.N29.Lower.B18.EarBankRun
public import DiskCovering.N29.Lower.B18.EarFirstExit
meta import DiskCovering.N29.Lower.B18.EarBankRun
meta import DiskCovering.N29.Lower.B18.EarFirstExit
meta import DiskCovering.N29.Lower.B18.PortCost
meta import DiskCovering.N29.Lower.B18.PortQuartic
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.NativeBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.EarBank
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
open scoped BigOperators Classical

def verifyRemaining (check : Fin 95→Finset (Fin 9)→Bool) : Bool :=
  decide (∀ t : Fin 95,∀ B : Finset (Fin 9),B.card≤2 →
    (∀ i∈B,slot i 1∉B) → (t,B)≠(probe,probeMask) → check t B=true)

def remaining : Bool := verifyRemaining verified

private def validEarMasks : List (Finset (Fin 9)) :=
  ([] : List (Finset (Fin 9))) ++
    [∅] ++
    (List.finRange 9).map (fun i => {i}) ++
    (List.finRange 9).flatMap fun i =>
      ((List.finRange 9).filter fun j => decide (i < j ∧ slot i 1 ≠ j ∧ slot j 1 ≠ i)).map fun j => {i, j}

private theorem validEarMasks_iff : ∀ B : Finset (Fin 9),
    B ∈ validEarMasks ↔ B.card ≤ 2 ∧ ∀ i ∈ B, slot i 1 ∉ B := by native_decide

private theorem rawRow_weight_indep (t : Fin 95) (B : Finset (Fin 9)) :
    Blend.Bank.weight (rawRow t B) = Blend.Bank.weight (rawRow t ∅) := by
  rfl

@[no_expose] def remainingFast : Bool :=
  (List.finRange 95).all fun t =>
    let es := edgesFor (faces t)
    let r0 := rawRow t ∅
    let E := Blend.Bank.eliminateFor es r0
    let gOk := Blend.Bank.gramFor es r0 E
    validEarMasks.all fun B =>
      if (t, B) = (probe, probeMask) then true
      else DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.verifiedWithElim (rawRow t B) B E gOk

private theorem verifyRemaining_iff (check : Fin 95 → Finset (Fin 9) → Bool) :
    verifyRemaining check = true ↔
      ∀ t : Fin 95, ∀ B : Finset (Fin 9), B.card ≤ 2 →
        (∀ i ∈ B, slot i 1 ∉ B) → (t, B) ≠ (probe, probeMask) → check t B = true := by
  unfold verifyRemaining
  rw [decide_eq_true_eq]

private theorem eliminateFor_congr_weight (es : Fin 60 → Node × Node) (r1 r2 : Blend.Bank.Row)
    (hw : Blend.Bank.weight r1 = Blend.Bank.weight r2) :
    Blend.Bank.eliminateFor es r1 = Blend.Bank.eliminateFor es r2 := by
  unfold Blend.Bank.eliminateFor Blend.Bank.initialFor
  rw [hw]

private theorem gramFor_congr_weight (es : Fin 60 → Node × Node) (r1 r2 : Blend.Bank.Row)
    (hw : Blend.Bank.weight r1 = Blend.Bank.weight r2) :
    Blend.Bank.gramFor es r1 (Blend.Bank.eliminateFor es r1) =
      Blend.Bank.gramFor es r2 (Blend.Bank.eliminateFor es r2) := by
  have he := eliminateFor_congr_weight es r1 r2 hw
  unfold Blend.Bank.gramFor
  rw [hw, he]

@[csimp] theorem remaining_eq_fast : remaining = remainingFast := by
  apply Bool.eq_iff_iff.mpr
  rw [show remaining = verifyRemaining verified from rfl, verifyRemaining_iff]
  unfold remainingFast
  rw [List.all_eq_true]
  constructor
  · intro hall t _
    rw [List.all_eq_true]
    intro B hB
    obtain ⟨hcard, hsep⟩ := (validEarMasks_iff B).mp hB
    by_cases hpr : (t, B) = (probe, probeMask)
    · rw [ite_eq_left hpr]
    · rw [ite_eq_right hpr]
      have h1 := hall t B hcard hsep hpr
      have hw := (rawRow_weight_indep t B).symm
      rw [gramFor_congr_weight (edgesFor (faces t)) (rawRow t ∅) (rawRow t B) hw,
          eliminateFor_congr_weight (edgesFor (faces t)) (rawRow t ∅) (rawRow t B) hw,
          DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.verifiedWithElim_eq]
      exact h1
  · intro hall t B hcard hsep hpr
    have ht := List.all_eq_true.mp (hall t (List.mem_finRange t)) B ((validEarMasks_iff B).mpr ⟨hcard, hsep⟩)
    rw [ite_eq_right hpr] at ht
    have hw := (rawRow_weight_indep t B).symm
    rw [gramFor_congr_weight (edgesFor (faces t)) (rawRow t ∅) (rawRow t B) hw,
        eliminateFor_congr_weight (edgesFor (faces t)) (rawRow t ∅) (rawRow t B) hw,
        DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.verifiedWithElim_eq] at ht
    exact ht

private theorem hvec_fn {n : ℕ} {α : Type} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  simp only [Vector.get, Vector.ofFn, Array.getElem_ofFn]; apply congrArg f; exact Fin.ext rfl

private inductive GridTree
  | leaf (rowUpper θ bill : ℚ) (preOk : Bool)
  | node (left right : GridTree)

private def evalGridTree (t : GridTree) (lw c cap lam : ℚ) : Bool :=
  match t with
  | .leaf rowUpper θ bill preOk => preOk && decide (lw * bill + lam * rowUpper + c * θ ≤ cap)
  | .node l r => evalGridTree l lw c cap lam && evalGridTree r lw c cap lam

private def mkGridTree (qs : Array (ℚ × ℚ × ℚ × ℚ)) : ℕ → Exact.Interval.Bounds → GridTree
  | 0, B =>
    let row := DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q
    let θ := Blend.Bank.cone B
    let preOk := row.check B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q &&
      Exact.Interval.InverseTrigUpper.asinCheck (1 / (B.lo - 1)) θ && decide (1 < B.lo)
    let bill := max ((B.lo - 1 - 4511250 / 1000000) ^ 2) ((DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q - 4511250 / 1000000) ^ 2)
    .leaf row.upper θ bill preOk
  | k + 1, B =>
    let row := DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q
    let θ := Blend.Bank.cone B
    let preOk := row.check B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q &&
      Exact.Interval.InverseTrigUpper.asinCheck (1 / (B.lo - 1)) θ && decide (1 < B.lo)
    let bill := max ((B.lo - 1 - 4511250 / 1000000) ^ 2) ((DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q - 4511250 / 1000000) ^ 2)
    if preOk then
      let rem := qs.filter fun (lw, lam, c, cap) =>
        !(decide (lw * bill + lam * row.upper + c * θ ≤ cap))
      if rem.isEmpty then .leaf row.upper θ bill true
      else .node (mkGridTree rem k (Geometry.Circle.HarmonicCapTree.leftHalf B))
                 (mkGridTree rem k (Geometry.Circle.HarmonicCapTree.rightHalf B))
    else
      .node (mkGridTree qs k (Geometry.Circle.HarmonicCapTree.leftHalf B))
            (mkGridTree qs k (Geometry.Circle.HarmonicCapTree.rightHalf B))

private theorem runWith_mono (r : Blend.Bank.Row) (i : Fin 9) (lam : ℚ) :
    ∀ (d1 d2 : ℕ) (B : Exact.Interval.Bounds), d1 ≤ d2 →
      Blend.Bank.runWith r i lam B d1 = true →
      Blend.Bank.runWith r i lam B d2 = true := by
  have step : ∀ (k : ℕ) (B : Exact.Interval.Bounds),
      Blend.Bank.runWith r i lam B k = true →
      Blend.Bank.runWith r i lam B (k + 1) = true := by
    intro k
    induction k with
    | zero =>
      intro B h
      rw [Blend.Bank.runWith.eq_1] at h
      rw [Blend.Bank.runWith.eq_2, Bool.or_eq_true]
      exact Or.inl h
    | succ k ih =>
      intro B h
      rw [Blend.Bank.runWith.eq_2, Bool.or_eq_true, Bool.and_eq_true] at h
      rw [Blend.Bank.runWith.eq_2, Bool.or_eq_true, Bool.and_eq_true]
      rcases h with hg | ⟨hl, hr⟩
      · exact Or.inl hg
      · exact Or.inr ⟨ih _ hl, ih _ hr⟩
  intro d1 d2 B hd h
  induction hd with
  | refl => exact h
  | step _ ih => exact step _ B ih

private theorem leaf_sound (r : Blend.Bank.Row) (i : Fin 9) (lam : ℚ)
    (B : Exact.Interval.Bounds)
    (ha : Blend.Bank.a r i = 4511250 / 1000000) (hb : Blend.Bank.b r i = 0)
    (h : ((DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q).check B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q &&
        Exact.Interval.InverseTrigUpper.asinCheck (1 / (B.lo - 1)) (Blend.Bank.cone B) &&
        decide (1 < B.lo)) = true ∧
      decide (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.lastWeight (Blend.Bank.weight r) i *
          max ((B.lo - 1 - 4511250 / 1000000) ^ 2) ((DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q - 4511250 / 1000000) ^ 2) +
        lam * (DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow B DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q).upper +
        Blend.Bank.charge r i * Blend.Bank.cone B ≤ Blend.Bank.ownerCap r i) = true) :
    Blend.Bank.guardWith r i lam B = true := by
  unfold Blend.Bank.guardWith
  dsimp only
  rcases h with ⟨hpre, hineq⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre hineq ⊢
  refine ⟨⟨hpre.1.1, hpre.1.2⟩, hpre.2, ?_⟩
  rw [ha, hb]
  simpa using hineq

private theorem mkGridTree_sound (qs : Array (ℚ × ℚ × ℚ × ℚ)) (k : ℕ)
    (B : Exact.Interval.Bounds) (r : Blend.Bank.Row) (i : Fin 9) (lam : ℚ)
    (ha : Blend.Bank.a r i = 4511250 / 1000000) (hb : Blend.Bank.b r i = 0) :
    evalGridTree (mkGridTree qs k B)
      (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.lastWeight (Blend.Bank.weight r) i) (Blend.Bank.charge r i)
      (Blend.Bank.ownerCap r i) lam = true →
      Blend.Bank.runWith r i lam B k = true := by
  induction k generalizing qs B with
  | zero =>
    intro h
    unfold mkGridTree evalGridTree at h
    rw [Bool.and_eq_true] at h
    rw [Blend.Bank.runWith.eq_1]
    exact leaf_sound r i lam B ha hb h
  | succ k ih =>
    intro h
    unfold mkGridTree at h
    dsimp only at h
    split_ifs at h with hpre hem
    · unfold evalGridTree at h
      rw [Bool.and_eq_true] at h
      rw [Blend.Bank.runWith.eq_2, Bool.or_eq_true]
      exact Or.inl (leaf_sound r i lam B ha hb ⟨hpre, h.2⟩)
    · unfold evalGridTree at h
      rw [Bool.and_eq_true] at h
      rw [Blend.Bank.runWith.eq_2, Bool.or_eq_true, Bool.and_eq_true]
      exact Or.inr ⟨ih _ _ h.1, ih _ _ h.2⟩
    · unfold evalGridTree at h
      rw [Bool.and_eq_true] at h
      rw [Blend.Bank.runWith.eq_2, Bool.or_eq_true, Bool.and_eq_true]
      exact Or.inr ⟨ih _ _ h.1, ih _ _ h.2⟩

private theorem intElem_canon_eq : ∀ (b : Fin 4 → Bool) (k : Fin 5),
    Energy.Analytic.QuarticSimplex.integerElementary (fun j => DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sign (b j)) k =
    Energy.Analytic.QuarticSimplex.integerElementary
      (fun j => DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sign (decide (j.val < (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.count b).val))) k := by
  decide

private def min5 (v : Vector ℤ 5) : ℤ :=
  min (v.get 0) (min (v.get 1) (min (v.get 2) (min (v.get 3) (v.get 4))))

private theorem min5_le (v : Vector ℤ 5) (k : Fin 5) : min5 v ≤ v.get k := by
  rcases k with ⟨k, hk⟩
  have hk0 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk0 with rfl | rfl | rfl | rfl | rfl <;> unfold min5 <;>
    simp [Fin.isValue, min_le_iff]

private theorem bank_ext (A B : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Bank)
    (hr : A.radius = B.radius) (hc : A.cap = B.cap) (ha : A.amp = B.amp)
    (hs : A.scalarTicks = B.scalarTicks) (he : A.energyTicks = B.energyTicks) (hk : A.cut = B.cut) :
    A = B := by
  cases A; cases B; simp only at hr hc ha hs he hk; subst hr hc ha hs he hk; rfl

private structure MaskPrecomp where
  mask : Finset (Fin 9)
  rad : ℚ
  cardPlus9 : ℚ
  capVec : Vector ℚ 36
  localCapVec : Vector ℚ 9
  ticks : Vector (Vector ℤ 5) 36
  radNonneg : Bool
  centerOk : Bool

private def zeroElim : Blend.Bank.Elimination :=
  { square := Vector.replicate 40 (Vector.replicate 40 0), gram := { factors := #[] } }

private def mkMaskPrecomp (B : Finset (Fin 9)) : MaskPrecomp :=
  let base := DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled (rawRow 0 ∅) B zeroElim
  let ticks := Vector.ofFn fun p : Fin 36 => base.scalarTicks p
  let rad := base.radius
  let capVec := Vector.ofFn fun p : Fin 36 => base.cap p
  let localCapVec := Vector.ofFn fun i : Fin 9 => DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.localCap B i
  let radNonneg := decide (0 ≤ rad)
  let centerOk := (List.finRange 36).all fun p => decide (|capVec.get p - rad| ≤ 7)
  { mask := B, rad := rad, cardPlus9 := ((9 + B.card : ℕ) : ℚ), capVec := capVec,
    localCapVec := localCapVec, ticks := ticks, radNonneg := radNonneg, centerOk := centerOk }

private def mkAmpVec (E : Blend.Bank.Elimination) : Vector ℚ 36 :=
  Vector.ofFn fun p : Fin 36 => 2 * DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q ^ 2 * Blend.Bank.conductance E p

private def mkEnVec (mp : MaskPrecomp) (ampVec : Vector ℚ 36) : Vector (Vector ℤ 5) 36 :=
  Vector.ofFn fun p : Fin 36 => Vector.ofFn fun cnt : Fin 5 =>
    ⌊ampVec.get p * (((mp.ticks.get p).get cnt : ℤ) : ℚ)⌋

private def mkBank (mp : MaskPrecomp) (ampVec : Vector ℚ 36) (enVec : Vector (Vector ℤ 5) 36) :
    DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Bank :=
  { radius := mp.rad, cap := mp.capVec.get, amp := ampVec.get,
    scalarTicks := mp.ticks.get, energyTicks := enVec.get, cut := -10000000000000 }

private theorem mkAmpVec_get (E : Blend.Bank.Elimination) (p : Fin 36) :
    (mkAmpVec E).get p = 2 * DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q ^ 2 * Blend.Bank.conductance E p :=
  hvec_fn _ p

private theorem mkBank_energyTicks (mp : MaskPrecomp) (ampVec : Vector ℚ 36)
    (enVec : Vector (Vector ℤ 5) 36) :
    (mkBank mp ampVec enVec).energyTicks = enVec.get := rfl

section
attribute [local irreducible] DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.sample DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.polarHi
  DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.cosBox DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sinBox DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.center
  Energy.Analytic.QuarticCosineInterval.errorUpper DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.rad DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.cap
  rawRow zeroElim

private theorem filled_scalar_at (r : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.R) (B : Finset (Fin 9)) (E : Blend.Bank.Elimination)
    (p : Fin 36) (k : Fin 5) :
    ((DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled r B E).scalarTicks p).get k = DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.sample (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank r B E) p k := by
  unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled; dsimp only; simp only [hvec_fn]

private theorem filled_energy_at (r : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.R) (B : Finset (Fin 9)) (E : Blend.Bank.Elimination)
    (p : Fin 36) (k : Fin 5) :
    ((DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled r B E).energyTicks p).get k =
      ⌊(DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank r B E).amp p * ↑(DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.sample (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank r B E) p k)⌋ := by
  unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled; dsimp only; simp only [hvec_fn]

private theorem filled_radius (r : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.R) (B : Finset (Fin 9)) (E : Blend.Bank.Elimination) :
    (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled r B E).radius = DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.rad B := by
  unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank; rfl

private theorem filled_cap (r : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.R) (B : Finset (Fin 9)) (E : Blend.Bank.Elimination) :
    (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled r B E).cap = DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.cap B := by
  unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank; rfl

private theorem filled_amp (r : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.R) (B : Finset (Fin 9)) (E : Blend.Bank.Elimination) :
    (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled r B E).amp = fun p => 2 * DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q ^ 2 * Blend.Bank.conductance E p := by
  unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank; rfl

private theorem filled_cut (r : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.R) (B : Finset (Fin 9)) (E : Blend.Bank.Elimination) :
    (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled r B E).cut = -10000000000000 := by
  unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank; rfl

private theorem blank_radius (r : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.R) (B : Finset (Fin 9)) (E : Blend.Bank.Elimination) :
    (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank r B E).radius = DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.rad B := by
  unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank; rfl

private theorem filled_center (r : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.R) (B : Finset (Fin 9)) (E : Blend.Bank.Elimination) (p : Fin 36) :
    DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.center (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled r B E) p = DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.cap B p - DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.rad B := by
  unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.center; rw [filled_cap, filled_radius]

private theorem blank_center (r : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.R) (B : Finset (Fin 9)) (E : Blend.Bank.Elimination) (p : Fin 36) :
    DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.center (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank r B E) p = DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.cap B p - DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.rad B := by
  unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.center DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank; rfl

private theorem filled_cosBox (r : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.R) (B : Finset (Fin 9)) (E : Blend.Bank.Elimination) (p : Fin 36) :
    DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.cosBox (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled r B E) p = DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.cosBox (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank r B E) p := by
  unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.cosBox; rw [filled_center, blank_center]

private theorem filled_sinBox (r : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.R) (B : Finset (Fin 9)) (E : Blend.Bank.Elimination) (p : Fin 36) :
    DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sinBox (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled r B E) p = DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sinBox (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank r B E) p := by
  unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sinBox; rw [filled_center, blank_center]

private theorem filled_polarHi (r : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.R) (B : Finset (Fin 9)) (E : Blend.Bank.Elimination)
    (p : Fin 36) (b : Fin 4 → Bool) :
    DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.polarHi (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled r B E) p b = DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.polarHi (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank r B E) p b := by
  unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.polarHi; rw [filled_cosBox, filled_sinBox, filled_radius, blank_radius]

private theorem blank_sample_indep (r1 r2 : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.R) (B : Finset (Fin 9))
    (E1 E2 : Blend.Bank.Elimination) (p : Fin 36) (k : Fin 5) :
    DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.sample (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank r1 B E1) p k = DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.sample (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank r2 B E2) p k := by
  unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.sample DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.polarHi DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.cosBox DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sinBox
  rw [blank_center, blank_center, blank_radius, blank_radius]

private theorem filled_checksBool_of_precomp (r : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.R) (B : Finset (Fin 9))
    (E : Blend.Bank.Elimination)
    (hrad : 0 ≤ DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.rad B)
    (hcen : ∀ p : Fin 36, |DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.cap B p - DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.rad B| ≤ 7)
    (hamp : ∀ p : Fin 36, 0 ≤ 2 * DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q ^ 2 * Blend.Bank.conductance E p)
    (hcut : (-10000000000000 : ℤ) ≤
      ∑ p : Fin 36, min5 ((DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled r B E).energyTicks p)) :
    DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.checksBool (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled r B E) = true := by
  unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.checksBool
  rw [decide_eq_true_eq]
  refine ⟨by rw [filled_radius]; exact hrad, ?_, ?_, ?_⟩
  · intro p
    rw [filled_center, filled_amp]
    exact ⟨hcen p, hamp p⟩
  · intro p b
    constructor
    · unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.scalar
      rw [filled_scalar_at, filled_cosBox, filled_sinBox, filled_radius, filled_polarHi, ← blank_radius r B E]
      have hpe : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.polarHi (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank r B E) p (fun j => decide (j.val < (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.count b).val)) =
          DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.polarHi (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank r B E) p b := by
        unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.polarHi
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [intElem_canon_eq b k]
      rw [← hpe]
      unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.sample
      have hfl := Int.floor_le
        ((1 - DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.polarHi (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank r B E) p (fun j => decide (j.val < (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.count b).val)) -
            Energy.Analytic.QuarticCosineInterval.errorUpper (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.cosBox (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank r B E) p)
              (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sinBox (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank r B E) p) (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank r B E).radius -
            DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.eps) * 10000000)
      linarith
    · unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.scalar
      rw [filled_energy_at, filled_scalar_at, filled_amp]
      have hamp' : (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank r B E).amp p = 2 * DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q ^ 2 * Blend.Bank.conductance E p := rfl
      rw [hamp']
      have hfl := Int.floor_le
        ((2 * DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q ^ 2 * Blend.Bank.conductance E p) *
          ((DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.sample (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank r B E) p (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.count b) : ℤ) : ℚ))
      linarith
  · intro t
    rw [filled_cut]
    have hsum : ∑ p : Fin 36, min5 ((DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled r B E).energyTicks p) ≤
        ∑ p : Fin 36, DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.entry (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled r B E) p t := by
      refine Finset.sum_le_sum fun p _ => ?_
      exact min5_le _ _
    exact hcut.trans hsum

private theorem precomp_bank_eq (r : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.R) (B : Finset (Fin 9)) (E : Blend.Bank.Elimination) :
    let mp := mkMaskPrecomp B
    let ampVec := mkAmpVec E
    let enVec := mkEnVec mp ampVec
    mkBank mp ampVec enVec = DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled r B E := by
  intro mp ampVec enVec
  apply bank_ext
  · unfold mp mkMaskPrecomp mkBank; dsimp only; exact filled_radius _ _ _
  · funext p; unfold mp mkMaskPrecomp mkBank; dsimp only; rw [hvec_fn, filled_cap, filled_cap]
  · funext p; unfold mkBank ampVec mkAmpVec; dsimp only; rw [hvec_fn, filled_amp]
  · funext p; apply Vector.ext; intro k hk
    change ((mp.ticks.get p).get ⟨k, hk⟩) = ((DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled r B E).scalarTicks p).get ⟨k, hk⟩
    unfold mp mkMaskPrecomp; dsimp only
    rw [hvec_fn, filled_scalar_at, filled_scalar_at]
    exact blank_sample_indep (rawRow 0 ∅) r B zeroElim E p ⟨k, hk⟩
  · funext p; apply Vector.ext; intro k hk
    change ((enVec.get p).get ⟨k, hk⟩) = ((DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled r B E).energyTicks p).get ⟨k, hk⟩
    dsimp only [enVec, ampVec, mkEnVec, mkAmpVec]
    rw [hvec_fn, hvec_fn, hvec_fn, filled_energy_at]
    have hsc1 : ((mp.ticks.get p).get ⟨k, hk⟩) = DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.sample (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank r B E) p ⟨k, hk⟩ := by
      unfold mp mkMaskPrecomp; dsimp only
      rw [hvec_fn, filled_scalar_at]
      exact blank_sample_indep (rawRow 0 ∅) r B zeroElim E p ⟨k, hk⟩
    rw [hsc1]
    rfl
  · exact (filled_cut r B E).symm

private theorem mkMaskPrecomp_radNonneg (B : Finset (Fin 9)) :
    (mkMaskPrecomp B).radNonneg = decide (0 ≤ DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.rad B) := by
  unfold mkMaskPrecomp; dsimp only; rw [filled_radius]

private theorem mkMaskPrecomp_centerOk (B : Finset (Fin 9)) :
    (mkMaskPrecomp B).centerOk = (List.finRange 36).all fun p =>
      decide (|DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.cap B p - DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.rad B| ≤ 7) := by
  unfold mkMaskPrecomp; dsimp only; simp only [hvec_fn, filled_cap, filled_radius]

private theorem mkMaskPrecomp_localCap (B : Finset (Fin 9)) (i : Fin 9) :
    (mkMaskPrecomp B).localCapVec.get i = DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.localCap B i := by
  unfold mkMaskPrecomp; dsimp only; exact hvec_fn _ i

private theorem mkMaskPrecomp_rad (B : Finset (Fin 9)) :
    (mkMaskPrecomp B).rad = DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.rad B := by
  unfold mkMaskPrecomp; dsimp only; exact filled_radius _ _ _

private theorem mkMaskPrecomp_cardPlus9 (B : Finset (Fin 9)) :
    (mkMaskPrecomp B).cardPlus9 = ((9 + B.card : ℕ) : ℚ) := rfl

private theorem mkMaskPrecomp_mask (B : Finset (Fin 9)) :
    (mkMaskPrecomp B).mask = B := rfl
end

private theorem rawRow_ab (t : Fin 95) (B : Finset (Fin 9)) (i : Fin 9) :
    Blend.Bank.a (rawRow t B) i = 4511250 / 1000000 ∧
    Blend.Bank.b (rawRow t B) i = 0 := by
  unfold rawRow Blend.Bank.a Blend.Bank.b
  simp [Vector.get]

private theorem rawRow_ab_q (t : Fin 95) (B : Finset (Fin 9)) (i : Fin 9) :
    Blend.Bank.a (rawRow t B) i = DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q ∧ Blend.Bank.b (rawRow t B) i = 0 := by
  obtain ⟨ha, hb⟩ := rawRow_ab t B i
  refine ⟨?_, hb⟩
  rw [ha]; norm_num [DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q]

@[no_expose] private def verifiedWithElimOpt (tree : GridTree) (mp : MaskPrecomp)
    (r : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.R) (E : Blend.Bank.Elimination) (gramOk : Bool) : Bool :=
  if !gramOk then false
  else
    let lwBase := Blend.Bank.weight r
    let gridOk := (List.finRange 9).all fun i =>
      let lam := Blend.Bank.angleWeight r / ↑(DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.multiplicity mp.mask i)
      evalGridTree tree (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.lastWeight lwBase i) (Blend.Bank.charge r i)
        (Blend.Bank.ownerCap r i) lam
    if !gridOk then
      DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.verifiedWithElim r mp.mask E gramOk
    else if !(mp.radNonneg && mp.centerOk) then
      DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.verifiedWithElim r mp.mask E gramOk
    else
      let ampVec := mkAmpVec E
      if !(List.finRange 36).all (fun p => decide (0 ≤ ampVec.get p)) then
        DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.verifiedWithElim r mp.mask E gramOk
      else
        let enVec := mkEnVec mp ampVec
        let minSum := ∑ p : Fin 36, min5 (enVec.get p)
        if !decide ((-10000000000000 : ℤ) ≤ minSum) then
          DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.verifiedWithElim r mp.mask E gramOk
        else
          let A := mkBank mp ampVec enVec
          let baseRat := ∑ i : Fin 9, Blend.Bank.κ r i * mp.localCapVec.get i -
            (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.fixedCost (Blend.Bank.weight r) + ∑ i : Fin 9, Blend.Bank.ownerCap r i -
              Blend.Bank.angleWeight r * (3141592 / 1000000 - mp.cardPlus9 * DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap))
          let kRat := fun u => (2 * mp.rad + DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.eps) / 4 * Blend.Bank.κ r u
          Lower.NativeKernel.Simplex.checkPortQuarticSym 9
            (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.quarticEntries A)
            (Lower.Classification.NativeBridge.ofRat (baseRat * 10000000))
            (Array.ofFn fun u => Lower.Classification.NativeBridge.ofRat (kRat u * 10000000))

section
attribute [local irreducible] DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.blank DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.sample
  DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.polarHi DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.cosBox DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sinBox DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.center
  Energy.Analytic.QuarticCosineInterval.errorUpper DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.rad DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.cap
  rawRow zeroElim mkMaskPrecomp mkGridTree mkAmpVec mkEnVec mkBank

private theorem verifiedWithElimOpt_eq
    (qs : Array (ℚ × ℚ × ℚ × ℚ)) (t : Fin 95) (B : Finset (Fin 9))
    (E : Blend.Bank.Elimination) (gramOk : Bool) :
    verifiedWithElimOpt (mkGridTree qs 13 { lo := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q - 1, hi := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q })
      (mkMaskPrecomp B) (rawRow t B) E gramOk =
      DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.verifiedWithElim (rawRow t B) B E gramOk := by
  by_cases hg : gramOk = true
  · subst hg
    have hab : ∀ i : Fin 9, Blend.Bank.a (rawRow t B) i = DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q ∧ Blend.Bank.b (rawRow t B) i = 0 :=
      fun i => rawRow_ab_q t B i
    by_cases hgrid : ((List.finRange 9).all fun i =>
        let lam := Blend.Bank.angleWeight (rawRow t B) / ↑(DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.multiplicity B i)
        evalGridTree (mkGridTree qs 13 { lo := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q - 1, hi := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q })
          (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.lastWeight (Blend.Bank.weight (rawRow t B)) i) (Blend.Bank.charge (rawRow t B) i)
          (Blend.Bank.ownerCap (rawRow t B) i) lam) = true
    · by_cases hpre : ((mkMaskPrecomp B).radNonneg && (mkMaskPrecomp B).centerOk) = true
      · by_cases hamp : ((List.finRange 36).all fun p => decide (0 ≤ (mkAmpVec E).get p)) = true
        · by_cases hcut : decide ((-10000000000000 : ℤ) ≤
              ∑ p : Fin 36, min5 ((mkEnVec (mkMaskPrecomp B) (mkAmpVec E)).get p)) = true
          · have hgrid' : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.grid (rawRow t B) B = true := by
              unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.grid
              rw [decide_eq_true_eq]
              intro i
              have hi := List.all_eq_true.mp hgrid i (List.mem_finRange i)
              dsimp only at hi
              have hrun13 := mkGridTree_sound qs 13 { lo := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q - 1, hi := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q } (rawRow t B) i
                (Blend.Bank.angleWeight (rawRow t B) / ↑(DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.multiplicity B i))
                (rawRow_ab t B i).1 (rawRow_ab t B i).2 hi
              exact runWith_mono (rawRow t B) i _ 13 28 _ (by omega) hrun13
            have hbank : mkBank (mkMaskPrecomp B) (mkAmpVec E) (mkEnVec (mkMaskPrecomp B) (mkAmpVec E)) =
                DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled (rawRow t B) B E :=
              precomp_bank_eq (rawRow t B) B E
            have hchk : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.checksBool (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled (rawRow t B) B E) = true := by
              rw [Bool.and_eq_true] at hpre
              refine filled_checksBool_of_precomp (rawRow t B) B E ?_ ?_ ?_ ?_
              · simpa only [mkMaskPrecomp_radNonneg, decide_eq_true_eq] using hpre.1
              · intro p
                have hcen := hpre.2
                rw [mkMaskPrecomp_centerOk, List.all_eq_true] at hcen
                exact of_decide_eq_true (hcen p (List.mem_finRange p))
              · intro p
                have hp := List.all_eq_true.mp hamp p (List.mem_finRange p)
                simpa only [mkAmpVec_get, decide_eq_true_eq] using hp
              · have hc := of_decide_eq_true hcut
                have henEq : (mkEnVec (mkMaskPrecomp B) (mkAmpVec E)).get =
                    (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.filled (rawRow t B) B E).energyTicks := by
                  rw [← mkBank_energyTicks (mkMaskPrecomp B) (mkAmpVec E) (mkEnVec (mkMaskPrecomp B) (mkAmpVec E)), hbank]
                rwa [← henEq]
            have hbase : ∑ i : Fin 9, Blend.Bank.κ (rawRow t B) i * (mkMaskPrecomp B).localCapVec.get i -
                (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.fixedCost (Blend.Bank.weight (rawRow t B)) + ∑ i : Fin 9, Blend.Bank.ownerCap (rawRow t B) i -
                  Blend.Bank.angleWeight (rawRow t B) * (3141592 / 1000000 - (mkMaskPrecomp B).cardPlus9 * DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap)) =
                ∑ i : Fin 9, Blend.Bank.κ (rawRow t B) i * DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.localCap B i - DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.amt (rawRow t B) B := by
              unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.amt
              simp only [mkMaskPrecomp_localCap, mkMaskPrecomp_cardPlus9]
            rw [DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.verifiedWithElim_of_precomp (rawRow t B) B E hab hgrid' hchk]
            unfold verifiedWithElimOpt
            dsimp only
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mkMaskPrecomp_mask, hgrid, hpre, hamp, hcut]
            rw [hbank, hbase, mkMaskPrecomp_rad]
          · have hcut' : decide ((-10000000000000 : ℤ) ≤
                ∑ p : Fin 36, min5 ((mkEnVec (mkMaskPrecomp B) (mkAmpVec E)).get p)) = false :=
              Bool.eq_false_iff.mpr hcut
            unfold verifiedWithElimOpt
            dsimp only
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mkMaskPrecomp_mask, hgrid, hpre, hamp, hcut',
              Bool.not_false]
        · have hamp' : ((List.finRange 36).all fun p => decide (0 ≤ (mkAmpVec E).get p)) = false :=
            Bool.eq_false_iff.mpr hamp
          unfold verifiedWithElimOpt
          dsimp only
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mkMaskPrecomp_mask, hgrid, hpre, hamp',
            Bool.not_false]
      · have hpre' : ((mkMaskPrecomp B).radNonneg && (mkMaskPrecomp B).centerOk) = false :=
          Bool.eq_false_iff.mpr hpre
        unfold verifiedWithElimOpt
        dsimp only
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mkMaskPrecomp_mask, hgrid, hpre',
          Bool.not_false]
    · have hgrid' : ((List.finRange 9).all fun i =>
          let lam := Blend.Bank.angleWeight (rawRow t B) / ↑(DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.multiplicity B i)
          evalGridTree (mkGridTree qs 13 { lo := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q - 1, hi := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q })
            (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.lastWeight (Blend.Bank.weight (rawRow t B)) i) (Blend.Bank.charge (rawRow t B) i)
            (Blend.Bank.ownerCap (rawRow t B) i) lam) = false := Bool.eq_false_iff.mpr hgrid
      unfold verifiedWithElimOpt
      dsimp only
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mkMaskPrecomp_mask, hgrid', Bool.not_false]
  · have hg' : gramOk = false := Bool.eq_false_iff.mpr hg
    subst hg'
    rw [DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.verifiedWithElim_false]
    unfold verifiedWithElimOpt
    simp only [Bool.not_false, ↓reduceIte]
end

@[no_expose] def remainingOpt : Bool :=
  let precomps : List MaskPrecomp := validEarMasks.map mkMaskPrecomp
  let qs : Array (ℚ × ℚ × ℚ × ℚ) :=
    (List.finRange 95).foldl (fun acc t =>
      precomps.foldl (fun acc2 mp =>
        if (t, mp.mask) = (probe, probeMask) then acc2
        else
          let r := rawRow t mp.mask
          let lwBase := Blend.Bank.weight r
          (List.finRange 9).foldl (fun acc3 i =>
            acc3.push (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.lastWeight lwBase i,
              Blend.Bank.angleWeight r / ↑(DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.multiplicity mp.mask i),
              Blend.Bank.charge r i,
              Blend.Bank.ownerCap r i)) acc2) acc) #[]
  let tree := mkGridTree qs 13 { lo := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q - 1, hi := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q }
  (List.finRange 95).all fun t =>
    let es := edgesFor (faces t)
    let r0 := rawRow t ∅
    let E := DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.eliminateFast es r0
    let gOk := DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.gramForFast es r0 E
    precomps.all fun mp =>
      if (t, mp.mask) = (probe, probeMask) then true
      else verifiedWithElimOpt tree mp (rawRow t mp.mask) E gOk

section
attribute [local irreducible] mkMaskPrecomp mkGridTree verifiedWithElimOpt
  Blend.Bank.eliminateFor Blend.Bank.gramFor rawRow faces edgesFor

theorem remainingFast_eq_opt : remainingFast = remainingOpt := by
  unfold remainingFast remainingOpt
  dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_map]
  constructor
  · intro h t ht mp ⟨B, hB, hmp⟩
    subst hmp
    have ht' := h t ht B hB
    rw [mkMaskPrecomp_mask, DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.eliminateFast_eq, DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.gramForFast_eq, verifiedWithElimOpt_eq]
    exact ht'
  · intro h t ht B hB
    have ht' := h t ht (mkMaskPrecomp B) ⟨B, hB, rfl⟩
    rw [mkMaskPrecomp_mask, DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.eliminateFast_eq, DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.gramForFast_eq, verifiedWithElimOpt_eq] at ht'
    exact ht'
end

@[csimp] theorem remaining_eq_opt : remaining = remainingOpt :=
  remaining_eq_fast.trans remainingFast_eq_opt

theorem remaining_checked : remaining=true := by native_decide

private theorem verifyRemaining_sound (check : Fin 95→Finset (Fin 9)→Bool)
    (ok : verifyRemaining check=true) (t : Fin 95) (B : Finset (Fin 9)) (card : B.card≤2)
    (sep : ∀ i∈B,slot i 1∉B) (other : (t,B)≠(probe,probeMask)) : check t B=true := by
  unfold verifyRemaining at ok
  exact (of_decide_eq_true ok) t B card sep other

noncomputable section
theorem exclude {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=18)
    {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a)
    (ear : EarPositions (onBlock D.labels.1 Q) (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) v)
    {x y : Fin n} (order : DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.Addressed (onBlock D.labels.1 Q) v x y) (fans : FanCounts D Q x y)
    (positive : 0<(earStarts (onBlock D.labels.1 Q) v).card)
    (small : 2*(starOnly (onBlock D.labels.1 Q) x y).card≤(live (earStarts (onBlock D.labels.1 Q) v)).card)
    (use : 1<(earStarts (onBlock D.labels.1 Q) v).card ∨ (starOnly (onBlock D.labels.1 Q) x y).card=2) : False := by
  by_cases first : (starOnly (onBlock D.labels.1 Q) x y).card=2 ∧ DiskCovering.N29.Lower.B18.Classification.Eighteen.EarFirst.startsHere (onBlock D.labels.1 Q) v x y ∧
      ∀ i,o i≠o (finRotate 9 i)
  · exact DiskCovering.N29.Lower.B18.Classification.Eighteen.EarFirst.exclude D L W hu hb P G ear order fans first.1 first.2.1 first.2.2
  let B := earStarts (onBlock D.labels.1 Q) v
  let k := (starOnly (onBlock D.labels.1 Q) x y).card
  have count := (finite_pairs B ear.2.1).1
  have bound : k<5 := by change 2*k≤(live B).card at small; omega
  let f : Fin 5 := ⟨k,bound⟩
  obtain ⟨j,hj,orig,_,_,_⟩ := DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.placement D P ear order fans
  obtain ⟨t,mask,widthEq⟩ := coverage B ear.2.1 positive j hj f fans.1 small use
  let o' := o ∘ perm j
  obtain ⟨P',G'⟩ := rotate_labels P G j
  have groups := actual_groups D L W hu P' G'
  have own (i) : o' i∈positiveOwners d := P'.2.2.1 i
  obtain ⟨w,z,wind,hw,lim,tips,raw,steps⟩ := placed D L W hu P G B ear.2.1 j hj f x y orig (faces t)
    (by rw [faces,mask,widthEq])
  by_cases probeMatch : (t,duplicates o')=(probe,probeMask)
  · have idx := congrArg Prod.fst probeMatch
    have marks := congrArg Prod.snd probeMatch
    change t=probe at idx
    subst t
    exact probe_impossible d o' marks.symm (fun i => owner_range L hu _ (own i)) (repeated_demand L hu hb _ groups own)
      w z wind hw lim tips raw steps
  · have ok := verifyRemaining_sound verified remaining_checked t (duplicates o') groups.2.1 groups.1 probeMatch
    exact DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.impossibleFor _ _ _ ok d o' rfl (fun i => owner_range L hu _ (own i)) (repeated_demand L hu hb _ groups own)
      w z wind hw lim tips raw steps

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.EarBank
