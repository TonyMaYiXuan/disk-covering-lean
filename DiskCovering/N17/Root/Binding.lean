module

public import DiskCovering.N17.Root.Actual
public import DiskCovering.N17.Root.Radius

@[expose] public section

/-! The certificate is tied to the pre-existing `RootSpec`: every sparse
row is the original row, and the center and box are the original rationals.
No alternative root predicate is used at the public boundary. -/

namespace DiskCovering.N17.Root

open SparseQuadratic

set_option maxHeartbeats 0 in
theorem actual_rows_binding (z : Fin 81 → ℝ) (i : Fin 81) :
    eval (Actual.rows i) z = equation z i := by
  fin_cases i <;>
    norm_num [Actual.rows, eval, linearEval, quadraticEval, equation] <;> ring

theorem actual_center_binding (i : Fin 81) :
    (Actual.center i : ℝ) = (centerNumerator i : ℝ) / centerDenominator := by
  simp only [Actual.center, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]

theorem actual_boxRadius_binding :
    (Actual.boxRadius : ℝ) = (boxNumerator : ℝ) / boxDenominator := by
  simp only [Actual.boxRadius, Rat.cast_div, Rat.cast_natCast]

theorem actual_spec_iff (z : Fin 81 → ℝ) :
    ((∀ i, |z i - (Actual.actual.center i : ℝ)| ≤ (Actual.actual.radius : ℝ)) ∧
      ∀ i, eval (Actual.actual.rows i) z = 0) ↔ RootSpec z := by
  change ((∀ i, |z i - (Actual.center i : ℝ)| ≤ (Actual.boxRadius : ℝ)) ∧
    ∀ i, eval (Actual.rows i) z = 0) ↔ RootSpec z
  simp only [actual_center_binding, actual_boxRadius_binding, actual_rows_binding, RootSpec]

end DiskCovering.N17.Root
