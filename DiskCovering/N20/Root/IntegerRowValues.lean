module

public import DiskCovering.N20.Root.IntegerScaling
public import DiskCovering.N20.Root.IntegerCurvature
public import DiskCovering.N20.Root.IntegerRuntime

@[expose] public section

/-! Actual source data in the same scaled integer coordinates used at runtime. -/
namespace DiskCovering.N20.Root.IntegerRuntime

open Quadratic IntegerArithmetic

def centerInt (i : Fin 198) : ℤ := Data.midpointNumerators.getD i.val 0

def inverseInt (i j : Fin 198) : ℤ :=
  (Data.inverseNumerators.getD i.val #[]).getD j.val 0

def valueInt (i : Fin 198) : ℤ :=
  valueNumerator (PolynomialData.polynomials i) centerInt qx

def partialInt (i j : Fin 198) : ℤ :=
  partialNumerator (PolynomialData.polynomials i) centerInt qx j

def massInt (i : Fin 198) : ℤ :=
  curvatureNumerator (PolynomialData.polynomials i)

theorem qx_pos : 0 < qx := by norm_num [qx]
theorem qy_pos : 0 < qy := by norm_num [qy]

theorem center_data (i : Fin 198) :
    Data.midpoint i = (centerInt i : ℚ) / (qx : ℚ) := by
  simp [Data.midpoint, Data.midpointScale, centerInt, qx, Array.getElem!_eq_getD]
  norm_num

theorem inverse_data (i j : Fin 198) :
    Data.inverse i j = (inverseInt i j : ℚ) / (qy : ℚ) := by
  simp [Data.inverse, Data.inverseScale, inverseInt, qy, Array.getElem!_eq_getD]
  norm_num
  rfl

private theorem center_function :
    (fun i => (centerInt i : ℚ) / (qx : ℚ)) = Data.midpoint := by
  funext i
  exact (center_data i).symm

theorem value_scale (i : Fin 198) :
    (PolynomialData.polynomials i).evalRat Data.midpoint * (qx : ℚ)^2 =
      (valueInt i : ℚ) := by
  have h := valueNumerator_scale (PolynomialData.polynomials i) centerInt qx
    (ne_of_gt qx_pos) (PolynomialData.actual_integral i)
  rw [center_function] at h
  exact h

theorem partial_scale (i j : Fin 198) :
    (PolynomialData.polynomials i).partialRat Data.midpoint j * (qx : ℚ) =
      (partialInt i j : ℚ) := by
  have h := partialNumerator_scale (PolynomialData.polynomials i) centerInt qx
    (ne_of_gt qx_pos) j (PolynomialData.actual_integral i)
  rw [center_function] at h
  exact h

theorem mass_cast (i : Fin 198) :
    (massInt i : ℚ) = (PolynomialData.polynomials i).curvature :=
  curvatureNumerator_scale _ (PolynomialData.actual_integral i)

end DiskCovering.N20.Root.IntegerRuntime
