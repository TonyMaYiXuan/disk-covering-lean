module

public import DiskCovering.N11.Lower.Candidate.SixthData

@[expose] public section

namespace DiskCovering.N11.Lower.Candidate.ProofTasks

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem actualTrig11_check :
    DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11.checkTrig DiskCovering.N11.Lower.Candidate.CandidateSixthData11.actual = true := by
  decide +kernel


end DiskCovering.N11.Lower.Candidate.ProofTasks
