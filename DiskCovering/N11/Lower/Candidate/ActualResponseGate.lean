module

public import DiskCovering.N11.Lower.Candidate.Response
meta import DiskCovering.N11.Lower.Candidate.Response

@[expose] public section

namespace DiskCovering.N11.Lower.Candidate.ProofTasks

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem actualResponse11_check :
    DiskCovering.N11.Lower.Candidate.CandidateResponse11.checkResponse11 DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual = true := by
  native_decide


end DiskCovering.N11.Lower.Candidate.ProofTasks
