module

public import DiskCovering.N11.Lower.Residual.Compressed.QuantitativeLower

@[expose] public section

namespace DiskCovering.N11.Lower.Residual.Compressed.ProofTasks
open Root (radius_positive)
open DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11 Classification.WeakCensus11

/-- R: actual realizations of each of the retained 51 slots are impossible
below the same radius.  This includes slot zero's wheel obligation. -/
def ResidualGoal : Prop :=
  ∀ k : Fin 54, k ∈ keepSlots →
    ∀ (θ : DiskCovering.N11.Lower.Residual.ResidualGeometry.Angle) (z : ℕ → Point) (ρ : ℝ),
      ρ < radius →
      DiskCovering.N11.Lower.Residual.ResidualGeometry.Realization (DiskCovering.N11.Lower.Residual.ResidualGeometry.actualCases k) θ z ρ → False

/-- Adapt the original compressed residual task's quantitative exit.
The new public contract removes no slot or mathematical exclusion. -/
theorem residualGoal_of_quantitative_lower
    (hlower : ∀ k : Fin 54, k ∈ keepSlots →
      ∀ (θ : DiskCovering.N11.Lower.Residual.ResidualGeometry.Angle) (z : ℕ → Point) (ρ : ℝ),
        DiskCovering.N11.Lower.Residual.ResidualGeometry.Realization (DiskCovering.N11.Lower.Residual.ResidualGeometry.actualCases k) θ z ρ →
          DiskCovering.N11.Lower.Classification.LowerTargets.tPlus + (1 / 2500 : ℝ) ≤ ρ ^ 2) : ResidualGoal := by
  intro k hk θ z ρ hsmall hreal
  have hρ0 := hreal.1
  have hbound := hlower k hk θ z ρ hreal
  have hroot := DiskCovering.N11.Lower.Classification.LowerTargets.radius_sq_lt_tPlus
  have hrpos := radius_positive
  nlinarith


/-- All retained realizations are excluded once the original two gates hold.
This endpoint does not import either actual-gate proof. -/
theorem residualGoal_of_fixed_checks (h : FixedChecks) : ResidualGoal :=
  residualGoal_of_quantitative_lower
    (residualQuantitativeLower_of_checks h)

end DiskCovering.N11.Lower.Residual.Compressed.ProofTasks
