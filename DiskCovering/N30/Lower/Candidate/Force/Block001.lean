module

public import DiskCovering.N30.Lower.Candidate.ForceRows
meta import DiskCovering.N30.Lower.Candidate.ForceRows

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Force.Stress
open DiskCovering.N30.Lower.Candidate.Stress (Site forceCheck)

theorem rows002_checked : ((List.finRange 30).drop 6 |>.take 3).all forceCheck = true := by
  native_decide

def rows002 : { xs : List Site // xs.all forceCheck = true } :=
  ⟨(List.finRange 30).drop 6 |>.take 3, rows002_checked⟩

theorem rows003_checked : ((List.finRange 30).drop 9 |>.take 3).all forceCheck = true := by
  native_decide

def rows003 : { xs : List Site // xs.all forceCheck = true } :=
  ⟨(List.finRange 30).drop 9 |>.take 3, rows003_checked⟩

end DiskCovering.N30.Lower.Candidate.Force.Stress
