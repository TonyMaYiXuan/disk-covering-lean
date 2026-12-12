module

public import DiskCovering.N16.Lower.Candidate.QuinticModeRounding

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N16.Lower.Candidate.QuinticCurvatureBudget

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Candidate.QuinticAnalysisInterface
open DiskCovering.N16.Lower.Candidate.QuinticModeRounding
open DiskCovering.N16.Lower.Candidate.QuinticSemantics
open DiskCovering.N16.Lower.Candidate.QuinticTableSemantics

theorem modeRoundingDelta_nonneg (m : Fin 2278) :
    0 ≤ modeRoundingDelta m := by
  have h : 0 ≤ modeRoundingDeltaRat m := by
    unfold modeRoundingDeltaRat modeCoefficientErrorRat
      modeCosTaylorResidual modeSinTaylorResidual
    apply add_nonneg
    · apply mul_nonneg
      · norm_num
      · apply add_nonneg
        · exact add_nonneg (abs_nonneg _) (abs_nonneg _)
        · exact mul_nonneg (abs_nonneg _)
            (by norm_num [Exact.Interval.RationalTrig.radianError])
    · have hscale : (0 : ℚ) ≤ (2 : ℚ) * |materializedFastCoefficient m| :=
        mul_nonneg (by norm_num) (abs_nonneg _)
      have htable : (0 : ℚ) ≤ tableRoundSlack + (1/10^15 : ℚ) := by
        norm_num [tableRoundSlack]
      exact mul_nonneg hscale htable
  dsimp [modeRoundingDelta]
  exact_mod_cast h

theorem curvature_budget_goal :
    CurvatureBudgetGoal modeRoundingDelta (1/1000000 : ℝ) (1/10^14 : ℝ) := by
  have hrat :
      (1/1000000 : ℚ) + (1/10^14 : ℚ) + curvatureErrorTotal ≤ safetyR := by
    simpa [curvatureBudgetCheck] using of_decide_eq_true curvatureBudgetCheck_true
  have hsum : (curvatureErrorTotal : ℝ) =
      ∑ m : Fin 2278, modeRoundingDelta m *
        ∑ d : Fin 11, (modeFrequency m d : ℝ)^2 := by
    simp [curvatureErrorTotal, modeRoundingDelta]
  have hreal :
      ((((1/1000000 : ℚ) + (1/10^14 : ℚ) + curvatureErrorTotal : ℚ) : ℝ)) ≤
        (safetyR : ℝ) := by
    exact_mod_cast hrat
  unfold CurvatureBudgetGoal
  rw [← hsum]
  norm_num [Rat.cast_add, Rat.cast_div, Rat.cast_pow] at hreal ⊢
  exact hreal

end DiskCovering.N16.Lower.Candidate.QuinticCurvatureBudget
