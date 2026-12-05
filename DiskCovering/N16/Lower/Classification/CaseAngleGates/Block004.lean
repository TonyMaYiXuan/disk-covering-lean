module

public import DiskCovering.N16.Lower.Classification.TargetIndices
meta import DiskCovering.N16.Lower.Classification.TargetIndices
public import DiskCovering.N16.Lower.Classification.CaseAngleSample
meta import DiskCovering.N16.Lower.Classification.CaseAngleSample

@[expose] public section

namespace DiskCovering.N16.Classification.CaseAngleGates.Block004

open DiskCovering.N16.Residual.Forest
open DiskCovering.N16.Classification

theorem checked : ((actual34.drop 24).take 6).all caseAngleCheck = true := by native_decide
end DiskCovering.N16.Classification.CaseAngleGates.Block004
