module

public import DiskCovering.N16.Lower.Classification.Input
meta import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.CaseAngleCompute
meta import DiskCovering.N16.Lower.Classification.CaseAngleCompute

@[expose] public section

namespace DiskCovering.N16.Lower.Classification



/-- First run the pure generator and original-table comparison on the actual
candidate before evaluating the complete 34-case family. -/
theorem candidate_caseAngle_checked :
    caseAngleCheck Input.candidateCase = true := by
  native_decide

end DiskCovering.N16.Lower.Classification
