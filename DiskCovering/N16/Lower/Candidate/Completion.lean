module

public import DiskCovering.N16.Lower.Candidate.RodBounds
public import DiskCovering.N16.Lower.Candidate.VarianceGap

@[expose] public section

namespace DiskCovering.N16.Candidate

open DiskCovering.N16.Root DiskCovering.N16.Classification

open RodBounds VarianceGap

/-- Full candidate bound on the original angle domain and same-root response. -/
theorem candidateGoal : Candidate.FullAngleInterface.CandidateGoal :=
  Candidate.FullAngleInterface.candidateGoal_of_fullAngleBounds
    rodBoundGoal varianceGapGoal

end DiskCovering.N16.Candidate
