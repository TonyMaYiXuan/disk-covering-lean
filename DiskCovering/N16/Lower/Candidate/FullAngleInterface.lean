module

public import DiskCovering.N16.Lower.Candidate.Lower
public import DiskCovering.N16.Root.Interface
public import DiskCovering.N16.Lower.Candidate.AnalyticAssembly

@[expose] public section

/-! Two independent full-domain exits for the original candidate goal.
These are proof contracts, not assertions that either exit is proved.
Neither task needs to import the other's implementation or an actual root check.
-/

namespace DiskCovering.N16.Lower.Candidate.FullAngleInterface
open Energy.Harmonic (targetVarianceGap)



open DiskCovering.N16.Root

open DiskCovering.N16.Root DiskCovering.N16.Lower.Candidate.Extension

def RodBoundGoal : Prop :=
  ∀ (_root : RootFiniteFacts) (θ : DiskCovering.N16.Lower.Candidate.Angle),
    DiskCovering.N16.Lower.Candidate.OrderedDomain θ → ∀ e : DiskCovering.N16.Lower.Candidate.Edge,
      sqDist (realization θ (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
        (realization θ (DiskCovering.N16.Lower.Candidate.Input.edges e).2) ≤ 2 * radius^2

def VarianceGapGoal : Prop :=
  ∀ (_root : RootFiniteFacts) (_balance : RootBalanceFacts) (θ : DiskCovering.N16.Lower.Candidate.Angle),
    DiskCovering.N16.Lower.Candidate.OrderedDomain θ →
      0 ≤ targetVarianceGap DiskCovering.N16.Lower.Candidate.Input.edges Root.StressModel.weights
        (realization θ) radius (3/20 : ℝ)

def CandidateGoal : Prop := Root.RootGoal → CandidateLowerGoal

/-- The two independent exits eliminate exactly the two existing analytic
premises. The original root and candidate identities are unchanged. -/
theorem candidateGoal_of_fullAngleBounds
    (rods : RodBoundGoal) (gap : VarianceGapGoal) : CandidateGoal := by
  intro facts
  exact DiskCovering.N16.Lower.Candidate.AnalyticAssembly.candidateLower_of_bounds facts.1 facts.2
    (rods facts.1) (gap facts.1 facts.2)

end DiskCovering.N16.Lower.Candidate.FullAngleInterface
