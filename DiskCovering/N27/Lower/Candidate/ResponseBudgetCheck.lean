module

public import DiskCovering.N27.Lower.Candidate.ResponseData
meta import DiskCovering.N27.Lower.Candidate.ResponseData

@[expose] public section

namespace DiskCovering.N27.Lower.Candidate.ResponseData

theorem budget_check : budgetCheck := by
  unfold budgetCheck
  native_decide

end DiskCovering.N27.Lower.Candidate.ResponseData
