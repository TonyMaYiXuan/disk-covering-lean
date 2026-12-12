module

public import DiskCovering.N30.Lower.Candidate.ForceRows
meta import DiskCovering.N30.Lower.Candidate.ForceRows

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Force.Stress
open DiskCovering.N30.Lower.Candidate.Stress (Site forceCheck)

theorem rows008_checked : ((List.finRange 30).drop 24 |>.take 3).all forceCheck = true := by
  native_decide

def rows008 : { xs : List Site // xs.all forceCheck = true } :=
  ⟨(List.finRange 30).drop 24 |>.take 3, rows008_checked⟩

theorem rows009_checked : ((List.finRange 30).drop 27 |>.take 3).all forceCheck = true := by
  native_decide

def rows009 : { xs : List Site // xs.all forceCheck = true } :=
  ⟨(List.finRange 30).drop 27 |>.take 3, rows009_checked⟩

end DiskCovering.N30.Lower.Candidate.Force.Stress
