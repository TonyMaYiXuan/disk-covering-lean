module

public import DiskCovering.N30.Lower.Candidate.ForceRows
meta import DiskCovering.N30.Lower.Candidate.ForceRows

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Force.Stress
open DiskCovering.N30.Lower.Candidate.Stress (Site forceCheck)

theorem rows004_checked : ((List.finRange 30).drop 12 |>.take 3).all forceCheck = true := by
  native_decide

def rows004 : { xs : List Site // xs.all forceCheck = true } :=
  ⟨(List.finRange 30).drop 12 |>.take 3, rows004_checked⟩

theorem rows005_checked : ((List.finRange 30).drop 15 |>.take 3).all forceCheck = true := by
  native_decide

def rows005 : { xs : List Site // xs.all forceCheck = true } :=
  ⟨(List.finRange 30).drop 15 |>.take 3, rows005_checked⟩

end DiskCovering.N30.Lower.Candidate.Force.Stress
