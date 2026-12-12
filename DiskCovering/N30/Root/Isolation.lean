module

public import DiskCovering.N30.Root.System
meta import DiskCovering.N30.Root.System

@[expose] public section

namespace DiskCovering.N30.Root
open Inputs Exact.Interval
open scoped BigOperators Matrix

noncomputable def center (i : Coord) : ℝ := (centerQ i : ℝ)

noncomputable def system (z : VectorR) (i : Coord) : ℝ := evalPoly z (polys i)

noncomputable def inverseMatrix : Matrix Coord Coord ℝ :=
  fun i j => (inverseQ i j : ℝ)

def inverseBox (i j : Coord) : Bounds := pointBounds (inverseQ i j)

def IsRoot (z : VectorR) : Prop :=
  z ∈ Exact.Root.BoxContraction.box center (delta : ℝ) ∧ system z = 0

theorem values_checked : ∀ i : Coord, evalPoly centerQ (polys i) = valueQ i := by
  native_decide

/- Each check refers to the complete polynomial for its source row. -/
theorem secants_checked : ∀ i j : Coord,
    Exact.Interval.IntervalCheckRow.check (.subset (secantBox seedBox j (polys i)) (secantEnclosure i j)) = true := by
  native_decide

theorem left_checked : ∀ i : Coord,
    ∑ j, absUpper (residualBox inverseBox secantEnclosure i j) ≤ kappa := by
  native_decide

theorem right_checked : ∀ i : Coord,
    ∑ j, absUpper (residualBox secantEnclosure inverseBox i j) ≤ (1/4 : ℚ) := by
  native_decide

theorem seed_checked : ∀ i : Coord, |∑ j, inverseQ i j * valueQ j| ≤ beta := by
  native_decide

theorem budgets : 0 ≤ beta ∧ 0 ≤ kappa ∧ kappa < 1 ∧ 0 ≤ halfWidth ∧ halfWidth ≤ delta ∧
    beta+kappa*delta ≤ delta ∧ beta+kappa*halfWidth ≤ halfWidth := by
  native_decide

theorem inverse_mem (i j : Coord) : Contains (inverseBox i j) (inverseMatrix i j) :=
  pointBounds_contains (inverseQ i j)

theorem coord_mem {z : VectorR} (hz : z ∈ Exact.Root.BoxContraction.box center (delta : ℝ))
    (i : Coord) : Contains (seedBox i) (z i) := by
  have h := abs_le.mp (hz i)
  change ((centerQ i - delta : ℚ) : ℝ) ≤ z i ∧ z i ≤ ((centerQ i + delta : ℚ) : ℝ)
  simp only [Rat.cast_sub, Rat.cast_add]
  change -(delta : ℝ) ≤ z i - (centerQ i : ℝ) ∧ z i - (centerQ i : ℝ) ≤ (delta : ℝ) at h
  constructor <;> linarith [h.1, h.2]

noncomputable def secantMatrix (x y : VectorR) : Matrix Coord Coord ℝ :=
  fun i j => secant x y j (polys i)

theorem secant_mem {x y : VectorR} (hx : x ∈ Exact.Root.BoxContraction.box center (delta : ℝ))
    (hy : y ∈ Exact.Root.BoxContraction.box center (delta : ℝ)) (i j : Coord) :
    Contains (secantEnclosure i j) (secantMatrix x y i j) :=
  Exact.Interval.subset (Exact.Interval.IntervalCheckRow.sound (secants_checked i j))
    (secantBox_contains (coord_mem hx) (coord_mem hy) j (polys i))

theorem system_difference (x y : VectorR) :
    system x - system y = (secantMatrix x y).mulVec (x-y) := by
  funext i
  exact poly_difference x y (polys i)

theorem inverse_injective : Function.Injective inverseMatrix.mulVec := by
  have hδ : 0 ≤ (delta : ℝ) := by exact_mod_cast budgets.2.2.2.1.trans budgets.2.2.2.2.1
  have hc := Exact.Root.BoxContraction.center_mem_box center hδ
  have h := residual_norm (secant_mem hc hc) inverse_mem
    (by decide +kernel : 0 ≤ (1/4 : ℚ)) right_checked
  apply Matrix.mulVec_injective_iff_isUnit.mpr
  exact Exact.Matrix.HarmonicResponse.isUnit_of_inverse_residual inverseMatrix (secantMatrix center center)
    h (by norm_num)

theorem center_residual (i : Coord) : |inverseMatrix.mulVec (system center) i| ≤ (beta : ℝ) := by
  have hf (j : Coord) : system center j = (valueQ j : ℝ) := by
    rw [system, ← values_checked j]
    exact cast_evalPoly centerQ (polys j)
  have h : ((|∑ j, inverseQ i j * valueQ j| : ℚ) : ℝ) ≤ (beta : ℝ) := Rat.cast_le.mpr (seed_checked i)
  simpa only [Rat.cast_abs, Rat.cast_sum, Rat.cast_mul, Matrix.mulVec, dotProduct,
    inverseMatrix, hf] using h

theorem coordinate_bound {x y : VectorR} (hx : x ∈ Exact.Root.BoxContraction.box center (delta : ℝ))
    (hy : y ∈ Exact.Root.BoxContraction.box center (delta : ℝ)) (i : Coord) :
    |(x-inverseMatrix.mulVec (system x)) i - (y-inverseMatrix.mulVec (system y)) i| ≤
      (kappa : ℝ) * ‖x-y‖ := by
  let J := secantMatrix x y
  have hnorm := residual_norm inverse_mem (secant_mem hx hy) budgets.2.1 left_checked
  have hlin : (x-inverseMatrix.mulVec (system x)) - (y-inverseMatrix.mulVec (system y)) =
      (1-inverseMatrix*J).mulVec (x-y) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      ← system_difference, Matrix.mulVec_sub]
    abel
  have hcoord := norm_le_pi_norm ((1-inverseMatrix*J).mulVec (x-y)) i
  rw [← hlin] at hcoord
  calc
    _ ≤ ‖(x-inverseMatrix.mulVec (system x)) - (y-inverseMatrix.mulVec (system y))‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using hcoord
    _ = ‖(1-inverseMatrix*J).mulVec (x-y)‖ := congrArg _ hlin
    _ ≤ Exact.Matrix.HarmonicResponse.rowNorm (1-inverseMatrix*J) * ‖x-y‖ :=
      Matrix.linfty_opNorm_mulVec _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)

theorem isolate (w : ℚ) (hw : 0 ≤ w) (hd : w ≤ delta) (hb : beta+kappa*w ≤ w) :
    ∃ z : VectorR, z ∈ Exact.Root.BoxContraction.box center (w : ℝ) ∧ system z = 0 ∧
      ∀ y ∈ Exact.Root.BoxContraction.box center (w : ℝ), system y = 0 → y = z := by
  apply Exact.Root.BoxContraction.exists_zero_and_unique system inverseMatrix center
    (w : ℝ) (beta : ℝ) (kappa : ℝ) (by exact_mod_cast hw)
    (by exact_mod_cast budgets.1) (by exact_mod_cast budgets.2.1)
    (by exact_mod_cast budgets.2.2.1) (by exact_mod_cast hb) inverse_injective center_residual
  intro x hx y hy
  exact coordinate_bound (fun j => (hx j).trans (Rat.cast_le.mpr hd))
    (fun j => (hy j).trans (Rat.cast_le.mpr hd))

theorem exists_unique : ∃! z : VectorR, IsRoot z := by
  obtain ⟨_, _, _, hw, hwd, hb, _⟩ := budgets
  obtain ⟨z, hz, hzero, hu⟩ := isolate delta (hw.trans hwd) le_rfl hb
  exact ⟨z, ⟨hz, hzero⟩, fun y hy => hu y hy.1 hy.2⟩

public theorem root_exists_unique : ∃! z : VectorR, IsRoot z := exists_unique

noncomputable def exactRoot : VectorR := Classical.choose exists_unique

theorem exactRoot_spec : IsRoot exactRoot := (Classical.choose_spec exists_unique).1

theorem eq_exactRoot {z : VectorR} (hz : IsRoot z) : z = exactRoot :=
  (Classical.choose_spec exists_unique).2 z hz

theorem sharpened (j : Coord) : |exactRoot j-center j| ≤ (halfWidth : ℝ) := by
  obtain ⟨_, _, _, hw, hwd, _, hb⟩ := budgets
  obtain ⟨z, hz, hzero, _⟩ := isolate halfWidth hw hwd hb
  have heq : z = exactRoot :=
    eq_exactRoot ⟨fun i => (hz i).trans (Rat.cast_le.mpr hwd), hzero⟩
  simpa only [← heq] using hz j

end DiskCovering.N30.Root
