module

public import DiskCovering.N30.Lower.Candidate.ForceRows
meta import DiskCovering.N30.Lower.Candidate.ForceRows

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Force.Stress
open DiskCovering.N30.Lower.Candidate.Stress (Site forceCheck)

theorem rows006_checked : ((List.finRange 30).drop 18 |>.take 3).all forceCheck = true := by
  native_decide

def rows006 : { xs : List Site // xs.all forceCheck = true } :=
  ⟨(List.finRange 30).drop 18 |>.take 3, rows006_checked⟩

theorem rows007_checked : ((List.finRange 30).drop 21 |>.take 3).all forceCheck = true := by
  native_decide

def rows007 : { xs : List Site // xs.all forceCheck = true } :=
  ⟨(List.finRange 30).drop 21 |>.take 3, rows007_checked⟩

end DiskCovering.N30.Lower.Candidate.Force.Stress
