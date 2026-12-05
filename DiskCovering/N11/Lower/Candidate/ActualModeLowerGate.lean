module

public import DiskCovering.N11.Lower.Candidate.SixthData
meta import DiskCovering.N11.Lower.Candidate.SixthData

@[expose] public section

namespace DiskCovering.N11.ProofTasks

theorem actualModeLowers11_check :
    CandidateSixthSchema11.checkModeLowers CandidateSixthData11.actual = true := by
  native_decide


end DiskCovering.N11.ProofTasks
