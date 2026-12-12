module

public import DiskCovering.Exact.Root.PolynomialContraction

@[expose] public section

namespace DiskCovering.Exact.Root.RationalContractionBounds

open scoped BigOperators _root_.Matrix

variable {n : ℕ}

/-- Interpret an exact inverse residual over the reals, with the order of
the matrix factors unchanged. -/
theorem residual_cast (A B : Matrix (Fin n) (Fin n) ℝ)
    (Q S : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ i j, A i j = (Q i j : ℝ)) (hB : ∀ i j, B i j = (S i j : ℝ))
    (i j : Fin n) : (1 - A * B) i j = ((1 - Q * S) i j : ℝ) := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, hA, hB, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul]
  congr 1
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem row_norm_le (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℚ) (hcast : ∀ i j, A i j = (Q i j : ℝ))
    (cap : ℚ) (nonneg : 0 ≤ cap) (checked : ∀ i, ∑ j, |Q i j| ≤ cap) :
    Matrix.HarmonicResponse.rowNorm A ≤ (cap : ℝ) := by
  apply Matrix.HarmonicResponse.rowNorm_le _ (by exact_mod_cast nonneg)
  intro i
  simp only [hcast]
  simpa only [Rat.cast_sum, Rat.cast_abs] using (Rat.cast_le.mpr (checked i) :
    ((∑ j, |Q i j| : ℚ) : ℝ) ≤ (cap : ℝ))

theorem vector_norm_le (x : Fin n → ℝ) (q : Fin n → ℚ)
    (hcast : ∀ i, x i = (q i : ℝ)) (cap : ℚ) (nonneg : 0 ≤ cap)
    (checked : ∀ i, |q i| ≤ cap) : ‖x‖ ≤ (cap : ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (by exact_mod_cast nonneg)).mpr
  intro i
  rw [hcast, Real.norm_eq_abs, ← Rat.cast_abs]
  exact Rat.cast_le.mpr (checked i)

end DiskCovering.Exact.Root.RationalContractionBounds
