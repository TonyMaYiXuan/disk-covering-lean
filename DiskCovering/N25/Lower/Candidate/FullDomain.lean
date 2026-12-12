module

public import DiskCovering.N25.Lower.Candidate.SixthActual
public import DiskCovering.N25.Lower.Candidate.RodBounds

@[expose] public section

/-! Closed source assembly for the whole candidate angle domain.

All certificate premises are supplied by the actual finite gates. Candidate
curvature now uses 3,504 D8 representatives with checked gauge transport;
the legacy 54,264-matrix acceptance module is outside this import closure.
The remaining arguments describe a competing realization of the original graph. -/

namespace DiskCovering.N25.Lower.Candidate
open Root (radius)

noncomputable section

theorem harmonicRodBound : HarmonicRodBoundGoal := actual_harmonic_rod_bound

theorem varianceGap_nonneg : VarianceGapGoal :=
  varianceGapGoal_of_second_nonneg Sixth.actual_second_nonneg

theorem candidate_lower (θ : Angle) (z : Vertex → Point) (ρ : ℝ)
    (hθ : OrderedDomain θ) (hz : Realization θ z ρ) : radius ≤ ρ :=
  candidate_lower_of_analytic_goals harmonicRodBound varianceGap_nonneg θ z ρ hθ hz


end
end DiskCovering.N25.Lower.Candidate
