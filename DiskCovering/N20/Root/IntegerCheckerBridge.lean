module

public import DiskCovering.N20.Root.Certificate
public import DiskCovering.N20.Root.IntegerFoldRows

@[expose] public section

/-! Identify the actual rational checker diagnostics with the row quantities
used by the integer representation. No finite checker is evaluated here. -/
namespace DiskCovering.N20.Root.IntegerRuntime

open scoped BigOperators

def rationalRow (ρ : ℚ) (i : Fin 198) : Prop :=
  rationalResidual i ≤ ρ / 2 ∧ rationalError i + ρ * rationalMass i ≤ 1 / 2

theorem correction_eq (ρ : ℚ) (i : Fin 198) :
    |(Checker.diagnostics (Actual.certificate ρ)).correction i| = rationalResidual i := by
  simp [Checker.diagnostics, Checker.freezeVector_eq, Checker.freezeMatrix_eq,
    Actual.certificate, rationalResidual, Matrix.mulVec, dotProduct]
  rw [show Checker.freezeMatrix Data.inverse = Data.inverse from Checker.freezeMatrix_eq _]

theorem budget_eq (ρ : ℚ) (i : Fin 198) :
    (Checker.diagnostics (Actual.certificate ρ)).budget i =
      rationalError i + ρ * rationalMass i := by
  simp [Checker.diagnostics, Checker.freezeVector_eq, Checker.freezeMatrix_eq,
    Actual.certificate, rationalError, rationalMass, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.one_apply]
  rw [show Checker.freezeMatrix Data.inverse = Data.inverse from Checker.freezeMatrix_eq _,
    show Checker.freezeMatrix (fun i j => (PolynomialData.polynomials i).partialRat Data.midpoint j) =
      (fun i j => (PolynomialData.polynomials i).partialRat Data.midpoint j) from
        Checker.freezeMatrix_eq _]

theorem check_iff_rows (ρ : ℚ) :
    Checker.check (Actual.certificate ρ) = true ↔
      0 < ρ ∧ ∀ i : Fin 198, rationalRow ρ i := by
  simp only [Checker.check, decide_eq_true_eq]
  change (0 < ρ ∧ ∀ i : Fin 198,
      |(Checker.diagnostics (Actual.certificate ρ)).correction i| ≤ ρ / 2 ∧
        (Checker.diagnostics (Actual.certificate ρ)).budget i ≤ 1 / 2) ↔ _
  simp only [correction_eq, budget_eq, rationalRow]

end DiskCovering.N20.Root.IntegerRuntime
