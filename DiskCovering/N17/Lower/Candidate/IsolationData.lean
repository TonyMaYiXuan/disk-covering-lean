module

public import DiskCovering.N17.Lower.Candidate.IsolationCriterion
meta import DiskCovering.N17.Lower.Candidate.IsolationCriterion

@[expose] public section

/-! The single large finite obligation for the original 82-dimensional
isolation certificate. Its mathematical consequences are proved separately. -/

namespace DiskCovering.N17.Lower.Candidate.IsolationData

set_option maxRecDepth 4096
set_option maxHeartbeats 0

theorem actual_check : DiskCovering.N17.Lower.Candidate.IsolationCriterion.check = true := by native_decide

end DiskCovering.N17.Lower.Candidate.IsolationData
