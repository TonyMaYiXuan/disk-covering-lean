module

public import DiskCovering.N30.Lower.Candidate.ForceRows
meta import DiskCovering.N30.Lower.Candidate.ForceRows

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Force.Stress
open DiskCovering.N30.Lower.Candidate.Stress (Site forceCheck)

theorem rows000_checked : ((List.finRange 30).drop 0 |>.take 3).all forceCheck = true := by
  native_decide

def rows000 : { xs : List Site // xs.all forceCheck = true } :=
  ⟨(List.finRange 30).drop 0 |>.take 3, rows000_checked⟩

theorem rows001_checked : ((List.finRange 30).drop 3 |>.take 3).all forceCheck = true := by
  native_decide

def rows001 : { xs : List Site // xs.all forceCheck = true } :=
  ⟨(List.finRange 30).drop 3 |>.take 3, rows001_checked⟩

end DiskCovering.N30.Lower.Candidate.Force.Stress
