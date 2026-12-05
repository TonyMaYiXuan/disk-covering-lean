module

public import DiskCovering.N11.Lower.Candidate.SixthData

@[expose] public section

namespace DiskCovering.N11.ProofTasks

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem actualTrig11_check :
    CandidateSixthSchema11.checkTrig CandidateSixthData11.actual = true := by
  decide +kernel


end DiskCovering.N11.ProofTasks
