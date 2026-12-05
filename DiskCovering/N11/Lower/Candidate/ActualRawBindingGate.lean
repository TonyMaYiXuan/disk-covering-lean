module

public import DiskCovering.N11.Lower.Candidate.SixthRawInteger
meta import DiskCovering.N11.Lower.Candidate.SixthRawInteger
public import DiskCovering.N11.Lower.Candidate.SixthData
meta import DiskCovering.N11.Lower.Candidate.SixthData

@[expose] public section

namespace DiskCovering.N11.ProofTasks

open CandidateSixthSchema11 CandidateSixthRawInteger11

set_option maxHeartbeats 0
set_option maxRecDepth 32768

/-- The fast summary checker is evaluated in Lean against the same actual
certificate and response-bound raw numerators as the original gate. -/
private theorem actualRawBinding11_summary_check :
    checkRawBindingSummary CandidateSixthData11.actual = true := by
  native_decide

/-- Preserve the original integer proposition as the public actual gate. -/
theorem actualRawBinding11_check :
    CandidateSixthSchema11.checkRawBindingInt CandidateSixthData11.actual = true := by
  rw [← checkRawBindingSummary_eq_checkRawBindingInt]
  exact actualRawBinding11_summary_check

/-- The original exact-rational raw binding follows from the accepted
integer-denominator check. -/
theorem actualRawBinding11_sound :
    CandidateSixthSchema11.checkRawBinding CandidateSixthData11.actual = true := by
  exact checkRawBindingInt_sound CandidateSixthData11.actual actualRawBinding11_check


end DiskCovering.N11.ProofTasks
