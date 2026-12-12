module

public import DiskCovering.N16.Lower.Classification.TargetIndices
meta import DiskCovering.N16.Lower.Classification.TargetIndices
public import DiskCovering.N16.Lower.Classification.CaseAngleSample
meta import DiskCovering.N16.Lower.Classification.CaseAngleSample

@[expose] public section

namespace DiskCovering.N16.Lower.Classification.CaseAngleGates.Block004




theorem checked : ((actual34.drop 24).take 6).all caseAngleCheck = true := by native_decide
end DiskCovering.N16.Lower.Classification.CaseAngleGates.Block004
