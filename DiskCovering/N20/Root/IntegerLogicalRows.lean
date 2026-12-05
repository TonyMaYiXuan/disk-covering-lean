module

public import DiskCovering.N20.Root.IntegerRowValues
public import Mathlib.Data.Rat.BigOperators

@[expose] public section

/-! Exact row quantities for the same root and their rational counterparts. -/
namespace DiskCovering.N20.Root.IntegerRuntime

open scoped BigOperators

def rationalError (i : Fin 198) : ℚ :=
  ∑ j : Fin 198, |(if i = j then 1 else 0) -
    ∑ k : Fin 198, Data.inverse i k * (PolynomialData.polynomials k).partialRat Data.midpoint j|

def rationalResidual (i : Fin 198) : ℚ :=
  |∑ k : Fin 198, Data.inverse i k * (PolynomialData.polynomials k).evalRat Data.midpoint|

def rationalMass (i : Fin 198) : ℚ :=
  ∑ k : Fin 198, |Data.inverse i k| * (PolynomialData.polynomials k).curvature

def errorInt (i : Fin 198) : ℤ :=
  ∑ j : Fin 198, |(if i = j then qy * qx else 0) -
    ∑ k : Fin 198, inverseInt i k * partialInt k j|

def residualInt (i : Fin 198) : ℤ :=
  |∑ k : Fin 198, inverseInt i k * valueInt k|

def curvatureInt (i : Fin 198) : ℤ :=
  ∑ k : Fin 198, |inverseInt i k| * massInt k

theorem inverse_scale (i j : Fin 198) :
    Data.inverse i j * (qy : ℚ) = (inverseInt i j : ℚ) := by
  have hq : (qy : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt qy_pos)
  rw [inverse_data]
  field_simp

theorem jacobian_row_scale (i j : Fin 198) :
    (∑ k : Fin 198, (inverseInt i k : ℚ) * (partialInt k j : ℚ)) =
      (∑ k : Fin 198, Data.inverse i k *
        (PolynomialData.polynomials k).partialRat Data.midpoint j) *
          ((qy : ℚ) * (qx : ℚ)) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [← inverse_scale, ← partial_scale]
  ring

theorem error_scale (i : Fin 198) :
    (errorInt i : ℚ) = rationalError i * ((qy : ℚ) * (qx : ℚ)) := by
  have hx : (0 : ℚ) < qx := by exact_mod_cast qx_pos
  have hy : (0 : ℚ) < qy := by exact_mod_cast qy_pos
  have hd : (0 : ℚ) ≤ (qy : ℚ) * qx := le_of_lt (mul_pos hy hx)
  unfold errorInt rationalError
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [jacobian_row_scale]
  calc
    _ = |((if i = j then 1 else 0 : ℚ) -
          ∑ k : Fin 198, Data.inverse i k *
            (PolynomialData.polynomials k).partialRat Data.midpoint j) *
          ((qy : ℚ) * qx)| := by
            congr 1
            by_cases h : i = j
            · simp [h]
              ring
            · simp [h]
    _ = _ := by rw [abs_mul, abs_of_nonneg hd]

theorem residual_scale (i : Fin 198) :
    (residualInt i : ℚ) = rationalResidual i * ((qy : ℚ) * (qx : ℚ)^2) := by
  have hx : (0 : ℚ) < qx := by exact_mod_cast qx_pos
  have hy : (0 : ℚ) < qy := by exact_mod_cast qy_pos
  have hd : (0 : ℚ) ≤ (qy : ℚ) * (qx : ℚ)^2 :=
    le_of_lt (mul_pos hy (sq_pos_of_pos hx))
  unfold residualInt rationalResidual
  push_cast
  calc
    _ = |(∑ k : Fin 198, Data.inverse i k *
          (PolynomialData.polynomials k).evalRat Data.midpoint) *
          ((qy : ℚ) * (qx : ℚ)^2)| := by
            congr 1
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro k _
            rw [← inverse_scale, ← value_scale]
            ring
    _ = _ := by rw [abs_mul, abs_of_nonneg hd]

theorem curvature_scale (i : Fin 198) :
    (curvatureInt i : ℚ) = rationalMass i * (qy : ℚ) := by
  have hy : (0 : ℚ) ≤ qy := by exact_mod_cast (le_of_lt qy_pos)
  unfold curvatureInt rationalMass
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [← inverse_scale, mass_cast, abs_mul, abs_of_nonneg hy]
  ring

end DiskCovering.N20.Root.IntegerRuntime
