module

public import DiskCovering.N11.Lower.Candidate.SixthData
meta import DiskCovering.N11.Lower.Candidate.SixthData

@[expose] public section

namespace DiskCovering.N11.Lower.Candidate.ProofTasks

theorem actualModeLowers11_check :
    DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11.checkModeLowers DiskCovering.N11.Lower.Candidate.CandidateSixthData11.actual = true := by
  native_decide


end DiskCovering.N11.Lower.Candidate.ProofTasks
