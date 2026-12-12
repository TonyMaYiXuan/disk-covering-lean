module

public import DiskCovering.N23.Root.Predicate
public import DiskCovering.N23.Root.Bindings
public import DiskCovering.Exact.Root.BoxCoordinateMeanValue
meta import DiskCovering.N23.Root.Predicate
meta import DiskCovering.N23.Root.Bindings
meta import DiskCovering.Exact.Root.BoxCoordinateMeanValue

@[expose] public section

/-! Banach isolation on the supplied four-dimensional box.  The interval
and derivative proofs use the same radical graph and the same preconditioner;
no decimal value, feasibility statement, or polynomial defines the root. -/

namespace DiskCovering.N23.Root

open scoped BigOperators Matrix

theorem inverse_preconditioner_rational :
    inversePreconditionerQ * preconditionerQ = 1 := by native_decide

theorem inverse_preconditioner_real :
    inversePreconditioner * preconditioner = 1 := by
  ext i j
  have h := congrFun (congrFun inverse_preconditioner_rational i) j
  have hc := congrArg (fun q : ℚ => (q : ℝ)) h
  simpa only [inversePreconditioner, preconditioner, Matrix.mul_apply,
    Matrix.one_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_one, Rat.cast_zero,
    apply_ite] using hc

theorem preconditioner_injective : Function.Injective preconditioner.mulVec := by
  intro x y h
  have hm := congrArg inversePreconditioner.mulVec h
  simpa only [Matrix.mulVec_mulVec, inverse_preconditioner_real,
    Matrix.one_mulVec] using hm

noncomputable def contractionMap (z : Vector) : Vector :=
  z - preconditioner.mulVec (equation z)

theorem contractionMap_derivative (z : Vector) (hz : z ∈ RootBox)
    (i j : Fin 4) :
    HasDerivAt (fun t => contractionMap (Function.update z j t) i)
      (Program.residual z i j) (z j) := by
  have hs := HasDerivAt.fun_sum
    (fun k (_ : k ∈ (Finset.univ : Finset (Fin 4))) =>
      (Program.equation_derivative z hz k j).const_mul (preconditioner i k))
  have h := (Program.coordinateInput z j i).sub hs
  rw [Program.residual_binding]
  simpa only [contractionMap, equation, Pi.sub_apply, Matrix.mulVec,
    dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply] using! h

private noncomputable def lowerCorner (i : Fin 4) : ℝ := midpoint i - halfWidth
private noncomputable def upperCorner (i : Fin 4) : ℝ := midpoint i + halfWidth

private theorem coordinateBox_iff (z : Vector) :
    Exact.Root.BoxCoordinateMeanValue.InBox lowerCorner upperCorner z ↔ z ∈ RootBox := by
  constructor
  · intro h i
    have hi := h i
    change midpoint i - halfWidth ≤ z i ∧ z i ≤ midpoint i + halfWidth at hi
    exact _root_.abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
  · intro h i
    have hi := _root_.abs_le.mp (h i)
    change midpoint i - halfWidth ≤ z i ∧ z i ≤ midpoint i + halfWidth
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

theorem contractionMap_coordinate_bound {x y : Vector}
    (hx : x ∈ RootBox) (hy : y ∈ RootBox) (i : Fin 4) :
    |contractionMap x i - contractionMap y i| ≤
      (4 * (derivativeCapQ : ℝ)) * ‖x-y‖ := by
  have hn : (0 : ℝ) ≤ (derivativeCapQ : ℝ) := by
    exact_mod_cast (show (0 : ℚ) ≤ derivativeCapQ by decide +kernel)
  exact Exact.Root.BoxCoordinateMeanValue.abs_sub_le
    (f := fun z => contractionMap z i)
    (d := fun j z => Program.residual z i j) hn
    (fun z hz j => contractionMap_derivative z ((coordinateBox_iff z).mp hz) i j)
    (fun z hz j => Program.residual_bound z ((coordinateBox_iff z).mp hz) i j)
    ((coordinateBox_iff x).mpr hx) ((coordinateBox_iff y).mpr hy)

theorem exists_unique_root : ∃! z : Vector, IsRoot z := by
  have hw : (0 : ℝ) ≤ halfWidth := by norm_num [halfWidth, widthQ]
  have he : (0 : ℝ) ≤ (correctionCapQ : ℝ) := by
    exact_mod_cast (show (0 : ℚ) ≤ correctionCapQ by decide +kernel)
  have hq : (0 : ℝ) ≤ 4 * (derivativeCapQ : ℝ) := by
    exact_mod_cast (show (0 : ℚ) ≤ 4 * derivativeCapQ by decide +kernel)
  have hq1 : 4 * (derivativeCapQ : ℝ) < 1 := by
    exact_mod_cast (show (4 : ℚ) * derivativeCapQ < 1 by decide +kernel)
  have hbudget : (correctionCapQ : ℝ) +
      (4 * (derivativeCapQ : ℝ)) * halfWidth ≤ halfWidth := by
    change (correctionCapQ : ℝ) + (4 * (derivativeCapQ : ℝ)) *
      (widthQ : ℝ) ≤ (widthQ : ℝ)
    exact_mod_cast (show correctionCapQ + (4 * derivativeCapQ) * widthQ ≤ widthQ
      by decide +kernel)
  obtain ⟨z, hz, heq, huniq⟩ := Exact.Root.BoxContraction.exists_zero_and_unique
    equation preconditioner midpoint halfWidth (correctionCapQ : ℝ)
    (4 * (derivativeCapQ : ℝ)) hw he hq hq1 hbudget preconditioner_injective
    Program.correction_bound
    (fun x hx y hy i => contractionMap_coordinate_bound hx hy i)
  exact ⟨z, ⟨hz, heq⟩, fun y hy => huniq y hy.1 hy.2⟩

theorem root_exists_unique : ∃! z : Vector, IsRoot z := exists_unique_root

end DiskCovering.N23.Root
