module

public import DiskCovering.N23.Lower.Candidate.KKTInput
public import DiskCovering.N23.Lower.Candidate.KKTLinear
public import DiskCovering.N23.Lower.Candidate.Reflection
public import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.Exact.Certificate.FiniteTable
public import DiskCovering.Exact.Matrix.HarmonicResponse
meta import DiskCovering.N23.Lower.Candidate.KKTInput
meta import DiskCovering.N23.Lower.Candidate.KKTLinear
meta import DiskCovering.N23.Lower.Candidate.Reflection
meta import DiskCovering.Exact.Matrix.HarmonicResponse

@[expose] public section

open DiskCovering.N23.Root.Internal (radius centers)

/-! Exact positive KKT multipliers for the same four-variable root.

The selected 38 equations are solved by their actual real inverse.  Eight
additional equations follow from three chart tangents and five odd
reflection projections of the exact residual projector.  Only small
rational interval gates enter the proof; numerical residuals are used
solely for invertibility and enclosure, never as exact stationarity.
-/
namespace DiskCovering.N23.Lower.Candidate.KKTCompletion
open Root (boundary faceWitness)
open scoped BigOperators Matrix
open Exact.Interval Energy.Graph.IntervalMatrixPositive Exact.Matrix.HarmonicResponse
open DiskCovering.N23.Lower.Candidate.KKTInput DiskCovering.N23.Lower.Candidate.ContactMechanics DiskCovering.N23.Lower.Candidate.GeometryBounds DiskCovering.N23.Lower.Candidate.ContactBounds
noncomputable section

def split : Fin 38 ⊕ Fin 8 ≃ Fin 46 where
  toFun := Sum.elim selectedRow omittedRow
  invFun := rowSlot
  left_inv := by
    intro s
    rcases s with i | i
    · fin_cases i <;> decide +kernel
    · fin_cases i <;> decide +kernel
  right_inv := by intro i; fin_cases i <;> decide +kernel

@[simp] theorem split_selected (i : Fin 38) : split (Sum.inl i) = selectedRow i := rfl
@[simp] theorem split_omitted (i : Fin 8) : split (Sum.inr i) = omittedRow i := rfl

noncomputable def A : Matrix (Fin 46) (Fin 38) ℝ :=
  augmented centers faceWitness boundary
noncomputable def S : Matrix (Fin 38) (Fin 38) ℝ := DiskCovering.N23.Lower.Candidate.KKTLinear.selected split A
def B : Matrix (Fin 38) (Fin 38) ℝ := fun i j => (inverseProposal i j : ℝ)
def target (i : Fin 46) : ℝ := if i = 45 then 1 else 0

@[noinline] def rectangleData {m n : ℕ} (f : Fin m → Fin n → Bounds) : Array (Array Bounds) :=
  Array.ofFn fun i => Array.ofFn fun j => f i j
def rectangleRead {m n : ℕ} (a : Array (Array Bounds)) (i : Fin m) (j : Fin n) : Bounds :=
  (a.getD i.val #[]).getD j.val (pointBounds 0)
theorem rectangleRead_data {m n : ℕ} (f : Fin m → Fin n → Bounds) (i : Fin m) (j : Fin n) :
    rectangleRead (rectangleData f) i j = f i j := by simp [rectangleRead,rectangleData]

private def facePrices (c q : Fin 23 → PointBox) (f : Fin 23) : Fin 3 → Bounds :=
  let x := c (faceOwner f 0)
  let u := subPoint (c (faceOwner f 1)) x
  let v := subPoint (c (faceOwner f 2)) x
  let z := subPoint (q f) x
  let inv := inverseBox (crossBox u v)
  let beta := mulBounds (crossBox z v) inv
  let gamma := mulBounds (crossBox u z) inv
  ![subBounds (subBounds (pointBounds 1) beta) gamma, beta, gamma]

private theorem facePrices_eq : facePrices centerBox faceWitnessBox = facePriceBox := rfl

private def outerPrices (c : Fin 23 → PointBox) (q : Fin 15 → PointBox)
    (b : Fin 15) : Fin 2 → Bounds :=
  let x := c (boundaryOwner b 0)
  let y := c (boundaryOwner b 1)
  let t := DiskCovering.N23.Lower.Candidate.ContactBounds.tangentBox (q b)
  let alpha := mulBounds (negBounds (dotBox y t)) (inverseBox (dotBox (subPoint x y) t))
  ![alpha, subBounds (pointBounds 1) alpha]

private theorem outerPrices_eq : outerPrices centerBox boundaryBox = outerPriceBox := rfl

private def gradientAt {n : Nat} (c : PointBox) (owner : Fin n → Fin 23)
    (prices : Fin n → Bounds) (q : PointBox) (i : Fin 23) : PointBox :=
  (sumBounds fun j => if owner j = i then
      mulBounds (scaleBounds (prices j) 2) (subBounds c.1 q.1) else pointBounds 0,
   sumBounds fun j => if owner j = i then
      mulBounds (scaleBounds (prices j) 2) (subBounds c.2 q.2) else pointBounds 0)

private theorem gradientAt_eq {n : Nat} (o : Fin n → Fin 23) (p : Fin n → Bounds)
    (q : PointBox) (i : Fin 23) :
    gradientAt (centerBox i) o p q i = starGradientBox o p q i := rfl

private def flatAt (boxes : Fin 23 → PointBox) (k : Fin 46) : Bounds :=
  if k.val % 2 = 0 then (boxes ⟨k.val/2,by omega⟩).1 else (boxes ⟨k.val/2,by omega⟩).2

private theorem flatAt_eq (boxes : Fin 23 → PointBox) (j : Fin 45) :
    flatAt boxes (DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate j) = flattenBox boxes j := rfl

@[no_expose] def contactArray : Array (Array Bounds) :=
  let c := (Vector.ofFn centerBox).get
  let q := (Vector.ofFn faceWitnessBox).get
  let z := (Vector.ofFn boundaryBox).get
  let fo := (Exact.Certificate.FiniteTable.materialize faceOwner).get
  let bo := (Exact.Certificate.FiniteTable.materialize boundaryOwner).get
  let coord := (Vector.ofFn DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate).get
  let fp := (Exact.Certificate.FiniteTable.materialize (facePrices c q)).get
  let op := (Exact.Certificate.FiniteTable.materialize (outerPrices c z)).get
  let gradients := Exact.Certificate.FiniteTable.materialize fun (k : Fin 38) (i : Fin 23) =>
    if h : k.val < 23 then
      let f : Fin 23 := ⟨k.val,h⟩
      gradientAt (c i) (fo f) (fp f) (q f) i
    else
      let b : Fin 15 := ⟨k.val - 23,by omega⟩
      gradientAt (c i) (bo b) (op b) (z b) i
  rectangleData fun (i : Fin 46) k => if h : i.val < 45 then
    Exact.Interval.Rounded.outward (10^60) (flatAt (gradients.get k) (coord ⟨i.val,h⟩))
    else pointBounds 1

private theorem contactArray_eq : contactArray = rectangleData augmentedBox := by
  simp only [contactArray, Exact.Certificate.FiniteTable.vector_get_ofFn, Exact.Certificate.FiniteTable.materialize_get,
    facePrices_eq, outerPrices_eq, gradientAt_eq, flatAt_eq]
  rfl

def contactBox (i : Fin 46) (k : Fin 38) : Bounds :=
  rectangleRead contactArray i k

theorem contactBox_eq (i : Fin 46) (k : Fin 38) : contactBox i k = augmentedBox i k := by
  rw [contactBox, contactArray_eq, rectangleRead_data]
attribute [irreducible] contactArray

theorem contactBox_contains (i : Fin 46) (k : Fin 38) : Contains (contactBox i k) (A i k) := by
  rw [contactBox_eq]
  exact augmentedBox_contains Root.exactRoot Root.exactRoot_isRoot.1 i k

def selectedDefectBox (i j : Fin 38) : Bounds :=
  subBounds (pointBounds (if i = j then 1 else 0))
    (sumBounds fun k => scaleBounds (contactBox (selectedRow k) j) (inverseProposal i k))

def selectedBounds (defect : Fin 38 → Fin 38 → Bounds) (inv : Fin 38 → Fin 38 → ℚ) : Prop :=
  (∀ i : Fin 38, ∑ j, absUpper (defect i j) ≤ defectBound) ∧
  (∀ i : Fin 38, ∑ j, |inv i j| ≤ inverseNormBound) ∧
  (0 ≤ defectBound ∧ defectBound < 1) ∧
  defectBound*inverseNormBound/(1-defectBound) ≤ inverseEntryError ∧
  (∀ i, inverseEntryError < multiplierProposal i)

instance (defect : Fin 38 → Fin 38 → Bounds) (inv : Fin 38 → Fin 38 → ℚ) :
    Decidable (selectedBounds defect inv) := by unfold selectedBounds; infer_instance

def selectedConditions : Prop := selectedBounds selectedDefectBox inverseProposal

def selectedGate : Bool := decide (selectedBounds selectedDefectBox inverseProposal)

private def support {n : Nat} (a : Fin n → Bounds) : Finset (Fin n) :=
  Finset.univ.filter (fun k => (a k).lo ≠ 0 ∨ (a k).hi ≠ 0)

private def sparseDot {n : Nat} (indices : Finset (Fin n)) (a : Fin n → Bounds)
    (b : Fin n → ℚ) : Bounds :=
  ⟨∑ k ∈ indices, min ((a k).lo * b k) ((a k).hi * b k),
    ∑ k ∈ indices, max ((a k).lo * b k) ((a k).hi * b k)⟩

private theorem sparseDot_eq {n : Nat} (a : Fin n → Bounds) (b : Fin n → ℚ) :
    sparseDot (support a) a b = sumBounds (fun k => scaleBounds (a k) (b k)) := by
  simp only [sparseDot, support, Finset.sum_filter, sumBounds,
    scaleBounds, mulBounds, pointBounds, min_self, max_self, Bounds.mk.injEq]
  constructor <;> apply Finset.sum_congr rfl <;> intro k _ <;>
    by_cases h : (a k).lo ≠ 0 ∨ (a k).hi ≠ 0
  all_goals first | rw [ite_eq_left h] |
    have hlo : (a k).lo = 0 := by tauto
    have hhi : (a k).hi = 0 := by tauto
    simp [hlo, hhi]

private def dotColumn {n : Nat} (inv : Fin n → ℚ) :
    List (Fin n × Bounds) → Bounds → Bounds
  | [], out => out
  | (k, c)::cs, out =>
    let q := inv k
    let lo := c.lo*q
    let hi := c.hi*q
    dotColumn inv cs ⟨out.lo + min lo hi, out.hi + max lo hi⟩

private theorem dotColumn_eq {n : Nat} (ks : List (Fin n)) (a : Fin n → Bounds)
    (inv : Fin n → ℚ) (out : Bounds) :
    dotColumn inv (ks.map fun k => (k,a k)) out =
    ⟨out.lo + (ks.map fun k => min ((a k).lo*inv k) ((a k).hi*inv k)).sum,
      out.hi + (ks.map fun k => max ((a k).lo*inv k) ((a k).hi*inv k)).sum⟩ := by
  induction ks generalizing out with
  | nil => cases out; simp [dotColumn]
  | cons k ks ih => simp only [List.map_cons, List.sum_cons, dotColumn, ih, add_assoc]

private def supportList {n : Nat} (a : Fin n → Bounds) : List (Fin n) :=
  (List.finRange n).filter (fun k =>
    let box := a k
    box.lo.num != 0 || box.hi.num != 0)

private theorem supportList_eq {n : Nat} (a : Fin n → Bounds) :
    (supportList a).toFinset = support a := by
  ext k
  simp [supportList, support, Rat.num_eq_zero]

private theorem dotColumn_sparse {n : Nat} (a : Fin n → Bounds) (inv : Fin n → ℚ) :
    dotColumn inv ((supportList a).map fun k => (k,a k)) (pointBounds 0) =
      sparseDot (support a) a inv := by
  have unique : (supportList a).Nodup := (List.nodup_finRange n).filter _
  rw [dotColumn_eq, ← supportList_eq]
  simp only [pointBounds, zero_add, sparseDot, Finset.sum, List.toFinset_val,
    List.dedup_eq_self.mpr unique, Multiset.map_coe, Multiset.sum_coe]

@[noinline] private def defectsCached (contacts : Array (Array Bounds)) (inv : Fin 38 → Fin 38 → ℚ) :
    Array (Array Bounds) :=
  let column := fun j k : Fin 38 => rectangleRead contacts (selectedRow k) j
  let columns := Vector.ofFn (fun j => (supportList (column j)).map (fun k => (k,column j k)))
  rectangleData fun i j : Fin 38 =>
    subBounds (pointBounds (if i = j then 1 else 0))
      (dotColumn (inv i) (columns.get j) (pointBounds 0))

private theorem defectsCached_eq (contacts : Array (Array Bounds)) (inv : Fin 38 → Fin 38 → ℚ)
    (i j : Fin 38) :
    rectangleRead (defectsCached contacts inv) i j =
      subBounds (pointBounds (if i = j then 1 else 0))
        (sumBounds fun k => scaleBounds (rectangleRead contacts (selectedRow k) j) (inv i k)) := by
  simp only [defectsCached, rectangleRead_data, Exact.Certificate.FiniteTable.vector_get_ofFn, dotColumn_sparse, sparseDot_eq]

private def checkSelected (defect : Fin 38 → Fin 38 → Bounds)
    (inv : Fin 38 → Fin 38 → ℚ) : Bool :=
  let rows := List.finRange 38
  (rows.all (fun i => decide (∑ j, absUpper (defect i j) ≤ defectBound)) &&
    (rows.all (fun i => decide (∑ j, |inv i j| ≤ inverseNormBound)) &&
    (decide (0 ≤ defectBound ∧ defectBound < 1) &&
    (decide (defectBound*inverseNormBound/(1-defectBound) ≤ inverseEntryError) &&
    rows.all (fun i => decide (inverseEntryError < multiplierProposal i))))))

private theorem checkSelected_sound (d : Fin 38 → Fin 38 → Bounds) (inv : Fin 38 → Fin 38 → ℚ) :
    checkSelected d inv = true ↔ selectedBounds d inv := by
  have all (p : Fin 38 → Prop) [DecidablePred p] :
      (List.finRange 38).all (fun i => decide (p i)) = true ↔ ∀ i, p i :=
    ⟨fun h i => of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i)),
      fun h => List.all_eq_true.mpr (fun i _ => decide_eq_true (h i))⟩
  simp only [checkSelected, selectedBounds, Bool.and_eq_true, all, decide_eq_true_eq]

@[noinline] private def selectedCheckWith (contacts : Array (Array Bounds))
    (inverse : Vector (Vector ℚ 38) 38) : Bool :=
  let inv := fun i j => (inverse.get i).get j
  let defects := defectsCached contacts inv
  checkSelected (rectangleRead defects) inv

/-- Bind the exact contact and inverse tables and visit only nonzero contacts. -/
@[no_expose] def selectedCheck : Bool :=
  selectedCheckWith contactArray inverseArray

theorem selectedCheck_eq : selectedCheck = selectedGate := by
  have defects : rectangleRead (defectsCached contactArray inverseProposal) = selectedDefectBox := by
    funext i j
    exact defectsCached_eq contactArray inverseProposal i j
  rw [Bool.eq_iff_iff]
  simp only [selectedCheck, selectedCheckWith, selectedGate, checkSelected_sound, decide_eq_true_eq, inverseArray_get]
  exact Iff.of_eq (congrArg (fun d => selectedBounds d inverseProposal) defects)

set_option compiler.extract_closed false in
theorem selected_checked : selectedGate = true :=
  selectedCheck_eq.symm.trans (show selectedCheck = true by native_decide)

private theorem selected_conditions : selectedConditions := by
  unfold selectedConditions
  exact of_decide_eq_true selected_checked

theorem selectedDefect_contains (i j : Fin 38) :
    Contains (selectedDefectBox i j) ((1-B*S) i j) := by
  change Contains (subBounds _ _) ((if i = j then 1 else 0)-∑ k, B i k*S k j)
  apply subBounds_contains
  · by_cases hij : i = j <;> simp [hij,pointBounds,Contains]
  · apply sumBounds_contains
    intro k
    have h := scaleBounds_contains (contactBox_contains (selectedRow k) j) (inverseProposal i k)
    simpa only [B,S,DiskCovering.N23.Lower.Candidate.KKTLinear.selected,split_selected,mul_comm] using h

theorem selected_defect : rowNorm (1-B*S) ≤ (defectBound : ℝ) := by
  have hc := selected_conditions
  apply rowNorm_le
  · exact_mod_cast hc.2.2.1.1
  · intro i
    calc
      (∑ j, |(1-B*S) i j|) ≤ ∑ j, (absUpper (selectedDefectBox i j) : ℝ) :=
        Finset.sum_le_sum fun j _ => absUpper_sound (selectedDefect_contains i j)
      _ ≤ (defectBound : ℝ) := by exact_mod_cast hc.1 i

theorem proposal_norm : rowNorm B ≤ (inverseNormBound : ℝ) := by
  have hc := selected_conditions
  apply rowNorm_le B (by norm_num [inverseNormBound])
  intro i
  change (∑ j, |(inverseProposal i j : ℝ)|) ≤ (inverseNormBound : ℝ)
  exact_mod_cast hc.2.1 i

theorem selected_isUnit : IsUnit S :=
  isUnit_of_inverse_residual S B selected_defect (by norm_num [defectBound])

theorem selected_left_inverse : S⁻¹*S = 1 :=
  Matrix.nonsing_inv_mul S (S.isUnit_iff_isUnit_det.mp selected_isUnit)
theorem selected_right_inverse : S*S⁻¹ = 1 :=
  Matrix.mul_nonsing_inv S (S.isUnit_iff_isUnit_det.mp selected_isUnit)

/-- A genuine inverse enclosure derived from the contraction defect. -/
theorem inverse_error : rowNorm (S⁻¹-B) ≤ (inverseEntryError : ℝ) := by
  have hi := (inverse_bound S B selected_defect
    (by norm_num [defectBound]) proposal_norm).2
  have hid : S⁻¹-B = (1-B*S)*S⁻¹ := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,selected_right_inverse,Matrix.mul_one]
  rw [hid]
  calc
    rowNorm ((1-B*S)*S⁻¹) ≤ rowNorm (1-B*S)*rowNorm S⁻¹ := rowNorm_mul _ _
    _ ≤ (defectBound : ℝ)*((inverseNormBound : ℝ)/(1-(defectBound : ℝ))) :=
      mul_le_mul selected_defect hi (rowNorm_nonneg _) (by norm_num [defectBound])
    _ ≤ (inverseEntryError : ℝ) := by
      have h := (selected_conditions).2.2.2.1
      have hh : ((defectBound*inverseNormBound/(1-defectBound) : ℚ) : ℝ) ≤
          (inverseEntryError : ℝ) := by exact_mod_cast h
      convert hh using 1
      push_cast
      ring

def trueInverseBox (i j : Fin 38) : Bounds :=
  ⟨inverseProposal i j-inverseEntryError,inverseProposal i j+inverseEntryError⟩

theorem trueInverseBox_contains (i j : Fin 38) : Contains (trueInverseBox i j) (S⁻¹ i j) := by
  have h := (entry_abs_le (S⁻¹-B) i j).trans inverse_error
  change |S⁻¹ i j-(inverseProposal i j : ℝ)| ≤ (inverseEntryError : ℝ) at h
  have hh := abs_le.mp h
  constructor <;> simp only [trueInverseBox,Rat.cast_sub,Rat.cast_add] <;> linarith

noncomputable def projector : Matrix (Fin 46) (Fin 46) ℝ :=
  DiskCovering.N23.Lower.Candidate.KKTLinear.residualProjector split A S⁻¹

theorem projector_left_null : projector*A = 0 :=
  DiskCovering.N23.Lower.Candidate.KKTLinear.projector_left_null split A S⁻¹ selected_left_inverse

theorem projector_selected (i : Fin 46) (j : Fin 38) :
    projector i (selectedRow j) = (if i = selectedRow j then 1 else 0)-(A*S⁻¹) i j := by
  classical
  have he (k : Fin 38) : selectedRow k = selectedRow j ↔ k = j := by
    rw [← split_selected k, ← split_selected j, split.injective.eq_iff, Sum.inl.injEq]
  simp [projector,DiskCovering.N23.Lower.Candidate.KKTLinear.residualProjector,DiskCovering.N23.Lower.Candidate.KKTLinear.restriction,
    Matrix.mul_apply,Matrix.sub_apply,Matrix.one_apply,he]

theorem projector_omitted (i : Fin 46) (j : Fin 8) :
    projector i (omittedRow j) = if i = omittedRow j then 1 else 0 := by
  classical
  have he (k : Fin 38) : selectedRow k ≠ omittedRow j := by
    intro h
    have hs : (Sum.inl k : Fin 38 ⊕ Fin 8) = Sum.inr j :=
      split.injective (show split (Sum.inl k) = split (Sum.inr j) from h)
    cases hs
  simp [projector,DiskCovering.N23.Lower.Candidate.KKTLinear.residualProjector,DiskCovering.N23.Lower.Candidate.KKTLinear.restriction,
    Matrix.mul_apply,Matrix.sub_apply,Matrix.one_apply,he]

def projectorBox (i u : Fin 46) : Bounds :=
  match rowSlot u with
  | Sum.inl j => subBounds (pointBounds (if i = u then 1 else 0))
      (sumBounds fun k => mulBounds (contactBox i k) (trueInverseBox k j))
  | Sum.inr _ => pointBounds (if i = u then 1 else 0)

private theorem cast_row_indicator (i u : Fin 46) :
    ((if i = u then 1 else 0 : ℚ) : ℝ) = (if i = u then 1 else 0) := by
  by_cases h : i = u <;> simp [h]

theorem projectorBox_contains (i u : Fin 46) : Contains (projectorBox i u) (projector i u) := by
  obtain ⟨s,rfl⟩ := split.surjective u
  rcases s with j | j
  · rw [split_selected,projector_selected]
    have hslot : rowSlot (selectedRow j) = Sum.inl j := split.left_inv (Sum.inl j)
    simp only [projectorBox,hslot]
    have hs := sumBounds_contains fun k =>
      mulBounds_contains (contactBox_contains i k) (trueInverseBox_contains k j)
    simpa only [cast_row_indicator,Matrix.mul_apply] using
      subBounds_contains (pointBounds_contains (if i = selectedRow j then 1 else 0 : ℚ)) hs
  · rw [split_omitted,projector_omitted]
    have hslot : rowSlot (omittedRow j) = Sum.inr j := split.left_inv (Sum.inr j)
    simp only [projectorBox,hslot]
    simpa only [cast_row_indicator] using
      pointBounds_contains (if i = omittedRow j then 1 else 0 : ℚ)

noncomputable def residualRows : Matrix (Fin 8) (Fin 46) ℝ :=
  fun i u => projector (omittedRow i) u
noncomputable def oddRows : Matrix (Fin 8) (Fin 46) ℝ :=
  residualRows-residualRows*DiskCovering.N23.Lower.Candidate.Reflection.D

theorem residualRows_left_null : residualRows*A = 0 := by
  ext i k
  exact congrFun (congrFun projector_left_null (omittedRow i)) k

theorem oddRows_left_null : oddRows*A = 0 :=
  DiskCovering.N23.Lower.Candidate.KKTLinear.odd_left_null A DiskCovering.N23.Lower.Candidate.Reflection.D DiskCovering.N23.Lower.Candidate.Reflection.P residualRows
    residualRows_left_null DiskCovering.N23.Lower.Candidate.Reflection.matrix_equivariance

theorem reflection_target : DiskCovering.N23.Lower.Candidate.Reflection.D.mulVec target = target := by
  funext i
  have h : DiskCovering.N23.Lower.Candidate.Reflection.D.mulVec target i = DiskCovering.N23.Lower.Candidate.Reflection.rowSign i*target (DiskCovering.N23.Lower.Candidate.Reflection.rowPermutation i) := by
    simp [Matrix.mulVec,dotProduct,DiskCovering.N23.Lower.Candidate.Reflection.D,ite_mul]
  rw [h]
  have h45p : DiskCovering.N23.Lower.Candidate.Reflection.rowPermutation 45 = 45 := by decide +kernel
  have h45s : DiskCovering.N23.Lower.Candidate.Reflection.rowSignInt 45 = 1 := by decide +kernel
  have hne : ∀ k : Fin 46, k ≠ 45 → DiskCovering.N23.Lower.Candidate.Reflection.rowPermutation k ≠ 45 := by decide +kernel
  by_cases hi : i = 45
  · subst hi
    simp [target, h45p, DiskCovering.N23.Lower.Candidate.Reflection.rowSign, h45s]
  · simp [target, hi, hne i hi]

theorem oddRows_target : oddRows.mulVec target = 0 :=
  DiskCovering.N23.Lower.Candidate.KKTLinear.odd_target_zero residualRows DiskCovering.N23.Lower.Candidate.Reflection.D target reflection_target

theorem oddRows_entry (i : Fin 8) (u : Fin 46) :
    oddRows i u = projector (omittedRow i) u-
      projector (omittedRow i) (DiskCovering.N23.Lower.Candidate.Reflection.rowPermutation u)*DiskCovering.N23.Lower.Candidate.Reflection.rowSign u := by
  have hiff (v : Fin 46) : DiskCovering.N23.Lower.Candidate.Reflection.rowPermutation v = u ↔ v = DiskCovering.N23.Lower.Candidate.Reflection.rowPermutation u := by
    constructor
    · intro h
      have hh := congrArg DiskCovering.N23.Lower.Candidate.Reflection.rowPermutation h
      simpa only [DiskCovering.N23.Lower.Candidate.Reflection.row_involution] using hh
    · intro h
      rw [h,DiskCovering.N23.Lower.Candidate.Reflection.row_involution]
  simp [oddRows,residualRows,Matrix.sub_apply,Matrix.mul_apply,DiskCovering.N23.Lower.Candidate.Reflection.D,
    hiff,mul_ite,DiskCovering.N23.Lower.Candidate.Reflection.rowSign_permutation]

theorem rowSign_cast (u : Fin 46) : (rowSignQ u : ℝ) = DiskCovering.N23.Lower.Candidate.Reflection.rowSign u := by
  have h : ∀ k : Fin 46, rowSignQ k = (DiskCovering.N23.Lower.Candidate.Reflection.rowSignInt k : ℚ) := by decide +kernel
  simpa [DiskCovering.N23.Lower.Candidate.Reflection.rowSign] using congrArg (Rat.cast : ℚ → ℝ) (h u)

def oddBox (i : Fin 8) (u : Fin 46) : Bounds :=
  subBounds (projectorBox (omittedRow i) u)
    (scaleBounds (projectorBox (omittedRow i) (DiskCovering.N23.Lower.Candidate.Reflection.rowPermutation u)) (rowSignQ u))

theorem oddBox_contains (i : Fin 8) (u : Fin 46) : Contains (oddBox i u) (oddRows i u) := by
  rw [oddRows_entry]
  have h := subBounds_contains (projectorBox_contains (omittedRow i) u)
    (scaleBounds_contains (projectorBox_contains (omittedRow i) (DiskCovering.N23.Lower.Candidate.Reflection.rowPermutation u)) (rowSignQ u))
  simpa only [oddBox,rowSign_cast] using h

noncomputable def leftRows : Matrix (Fin 8) (Fin 46) ℝ :=
  fun i u => if h : i.val < 3 then DiskCovering.N23.Lower.Candidate.RootContactKernel.tangent ⟨i.val,h⟩ u
    else oddRows (oddSource ⟨i.val-3,by omega⟩) u

theorem leftRows_left_null : leftRows*A = 0 := by
  ext i k
  change (∑ u, leftRows i u*A u k) = 0
  by_cases hi : i.val < 3
  · have h := DiskCovering.N23.Lower.Candidate.RootContactKernel.tangent_left_kernel ⟨i.val,hi⟩ k
    simp only [leftRows,dite_eq_left hi,A]
    convert h using 1
    apply Finset.sum_congr rfl
    intro u _
    ring
  · simp only [leftRows,dite_eq_right hi]
    exact congrFun (congrFun oddRows_left_null (oddSource ⟨i.val-3,by omega⟩)) k

theorem tangent_target (j : Fin 3) :
    (∑ u : Fin 46, DiskCovering.N23.Lower.Candidate.RootContactKernel.tangent j u*target u) = 0 := by
  simp [target,mul_ite,DiskCovering.N23.Lower.Candidate.RootContactKernel.tangent_normalization]

theorem leftRows_target : leftRows.mulVec target = 0 := by
  funext i
  change (∑ u, leftRows i u*target u) = 0
  by_cases hi : i.val < 3
  · simp only [leftRows,dite_eq_left hi]
    exact tangent_target ⟨i.val,hi⟩
  · simp only [leftRows,dite_eq_right hi]
    exact congrFun oddRows_target (oddSource ⟨i.val-3,by omega⟩)

def tangentBox (j : Fin 3) (u : Fin 46) : Bounds :=
  if h : u.val < 45 then
    flattenBox (centerDerivativeBox j.succ) ⟨u.val,h⟩ else pointBounds 0

theorem tangentBox_contains (j : Fin 3) (u : Fin 46) :
    Contains (tangentBox j u) (DiskCovering.N23.Lower.Candidate.RootContactKernel.tangent j u) := by
  unfold tangentBox DiskCovering.N23.Lower.Candidate.RootContactKernel.tangent DiskCovering.N23.Lower.Candidate.Constraints.tangent
  split_ifs
  · exact flattenBox_contains _ _
      (centerDerivativeBox_contains Root.exactRoot Root.exactRoot_isRoot.1 j.succ) _
  · simpa only [Rat.cast_zero] using pointBounds_contains 0

def leftRowsBox (i : Fin 8) (u : Fin 46) : Bounds :=
  if h : i.val < 3 then tangentBox ⟨i.val,h⟩ u
  else oddBox (oddSource ⟨i.val-3,by omega⟩) u

theorem leftRowsBox_contains (i : Fin 8) (u : Fin 46) :
    Contains (leftRowsBox i u) (leftRows i u) := by
  unfold leftRowsBox leftRows
  split_ifs
  · exact tangentBox_contains _ _
  · exact oddBox_contains _ _

noncomputable def Q : Matrix (Fin 8) (Fin 8) ℝ := DiskCovering.N23.Lower.Candidate.KKTLinear.remaining split leftRows
def Qproposal : Matrix (Fin 8) (Fin 8) ℝ := fun i j => (completionInverseProposal i j : ℝ)

def completionDefectBox (i j : Fin 8) : Bounds :=
  subBounds (pointBounds (if i = j then 1 else 0))
    (sumBounds fun k => scaleBounds (leftRowsBox k (omittedRow j)) (completionInverseProposal i k))

def completionGate : Bool := decide (
  ∀ i : Fin 8, ∑ j, absUpper (completionDefectBox i j) ≤ (1/2 : ℚ))

private def projectorRead (contact : Fin 46 → Fin 38 → Bounds) (i u : Fin 46) : Bounds :=
  match rowSlot u with
  | Sum.inl j => subBounds (pointBounds (if i = u then 1 else 0))
      (sumBounds fun k => mulBounds (contact i k) (trueInverseBox k j))
  | Sum.inr _ => pointBounds (if i = u then 1 else 0)

/-- Read the reflection and sign only at the eight omitted coordinates. -/
private def omittedReflection (j : Fin 8) : Fin 46 × ℚ :=
  (#v[(25,1), (26,-1), (33,1), (21,1), (22,-1), (23,1), (37,1), (38,-1)] :
    Vector (Fin 46 × ℚ) 8).get j

private theorem omittedReflection_eq (j : Fin 8) :
    omittedReflection j = (DiskCovering.N23.Lower.Candidate.Reflection.rowPermutation (omittedRow j), rowSignQ (omittedRow j)) := by
  fin_cases j <;> decide +kernel

private def leftRowsRead (contact : Fin 46 → Fin 38 → Bounds) (i j : Fin 8) : Bounds :=
  let u := omittedRow j
  if h : i.val < 3 then tangentBox ⟨i.val,h⟩ u
  else
    let row := omittedRow (oddSource ⟨i.val-3,by omega⟩)
    let (v, sign) := omittedReflection j
    subBounds (projectorRead contact row u)
      (scaleBounds (projectorRead contact row v) sign)

private theorem leftRowsRead_eq (i j : Fin 8) :
    leftRowsRead (rectangleRead contactArray) i j = leftRowsBox i (omittedRow j) := by
  unfold leftRowsRead leftRowsBox oddBox projectorRead projectorBox contactBox
  rw [omittedReflection_eq]

@[noinline] private def completionCheckWith (contacts : Array (Array Bounds)) : Bool :=
  let q := rectangleData fun i j : Fin 8 => leftRowsRead (rectangleRead contacts) i j
  let defects := rectangleData fun i j : Fin 8 =>
    subBounds (pointBounds (if i = j then 1 else 0))
      (sumBounds fun k => scaleBounds (rectangleRead q k j) (completionInverseProposal i k))
  (List.finRange 8).all (fun i => decide
    (∑ j : Fin 8, absUpper (rectangleRead defects i j) ≤ (1/2 : ℚ)))

@[no_expose] def completionCheck : Bool := completionCheckWith contactArray

theorem completionCheck_eq : completionCheck = completionGate := by
  rw [Bool.eq_iff_iff, completionGate, decide_eq_true_eq]
  simp only [completionCheck, completionCheckWith, List.all_eq_true, decide_eq_true_eq,
    completionDefectBox, rectangleRead_data, leftRowsRead_eq]
  exact ⟨fun h i => h i (List.mem_finRange i), fun h i _ => h i⟩

set_option compiler.extract_closed false in
theorem completion_checked : completionGate = true :=
  completionCheck_eq.symm.trans (show completionCheck = true by native_decide)

theorem completionDefect_contains (i j : Fin 8) :
    Contains (completionDefectBox i j) ((1-Qproposal*Q) i j) := by
  change Contains (subBounds _ _) ((if i = j then 1 else 0)-∑ k, Qproposal i k*Q k j)
  apply subBounds_contains
  · by_cases hij : i = j <;> simp [hij,pointBounds,Contains]
  · apply sumBounds_contains
    intro k
    have h := scaleBounds_contains (leftRowsBox_contains k (omittedRow j)) (completionInverseProposal i k)
    simpa only [Qproposal,Q,DiskCovering.N23.Lower.Candidate.KKTLinear.remaining,split_omitted,mul_comm] using h

theorem completion_isUnit : IsUnit Q := by
  apply isUnit_of_inverse_residual Q Qproposal (η := 1/2) ?_ (by norm_num)
  apply rowNorm_le (1-Qproposal*Q) (by norm_num)
  intro i
  calc
    (∑ j, |(1-Qproposal*Q) i j|) ≤ ∑ j, (absUpper (completionDefectBox i j) : ℝ) :=
      Finset.sum_le_sum fun j _ => absUpper_sound (completionDefect_contains i j)
    _ ≤ 1/2 := by
      have h := (Rat.cast_le (K:=ℝ)).mpr ((of_decide_eq_true completion_checked) i)
      simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h

/-- These are the actual normalized positive multipliers. -/
noncomputable def multiplier (i : Fin 38) : ℝ := S⁻¹ i 0

theorem selected_target (i : Fin 38) : target (selectedRow i) = if i = 0 then 1 else 0 := by
  have first : selectedRow 0 = 45 := by decide +kernel
  by_cases hi : i = 0
  · simp [target, hi, first]
  · have away : selectedRow i ≠ 45 := by
      intro hit
      exact hi (Sum.inl.inj (split.injective
        (show split (Sum.inl i) = split (Sum.inl 0) from hit.trans first.symm)))
    simp [target, hi, away]

theorem solution_eq_multiplier : DiskCovering.N23.Lower.Candidate.KKTLinear.solution split S⁻¹ target = multiplier := by
  funext i
  simp [DiskCovering.N23.Lower.Candidate.KKTLinear.solution,split_selected,selected_target,Matrix.mulVec,dotProduct,mul_ite,multiplier]

theorem full_equation : A.mulVec multiplier = target := by
  rw [← solution_eq_multiplier]
  exact DiskCovering.N23.Lower.Candidate.KKTLinear.full_system split A S⁻¹ leftRows Q⁻¹ target
    selected_right_inverse leftRows_left_null leftRows_target
    (Matrix.nonsing_inv_mul Q (Q.isUnit_iff_isUnit_det.mp completion_isUnit))

theorem multiplier_error (i : Fin 38) :
    |multiplier i-(multiplierProposal i : ℝ)| ≤ (inverseEntryError : ℝ) := by
  rw [multiplierProposal_binding]
  exact (entry_abs_le (S⁻¹-B) i 0).trans inverse_error

theorem multiplier_positive (i : Fin 38) : 0 < multiplier i := by
  have hp : (inverseEntryError : ℝ) < (multiplierProposal i : ℝ) := by
    exact_mod_cast (selected_conditions).2.2.2.2 i
  have h := (abs_le.mp (multiplier_error i)).1
  linarith

theorem multiplier_sum : (∑ i, multiplier i) = 1 := by
  have h := congrFun full_equation 45
  simpa [A,augmented,Matrix.mulVec,dotProduct,target] using h

end
end DiskCovering.N23.Lower.Candidate.KKTCompletion
