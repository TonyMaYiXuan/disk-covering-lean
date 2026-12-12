module

public import DiskCovering.N16.Lower.Candidate.RodBounds
public import DiskCovering.N16.Lower.Candidate.VarianceGap

@[expose] public section

namespace DiskCovering.N16.Lower.Candidate

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Candidate.RodBounds DiskCovering.N16.Lower.Candidate.VarianceGap

/-- Full candidate bound on the original angle domain and same-root response. -/
theorem candidateGoal : FullAngleInterface.CandidateGoal :=
  FullAngleInterface.candidateGoal_of_fullAngleBounds
    rodBoundGoal varianceGapGoal

end DiskCovering.N16.Lower.Candidate
