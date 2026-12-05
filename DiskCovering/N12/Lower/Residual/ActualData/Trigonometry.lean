module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Residual.Actual
theorem trigTable_checked : tableCheck trigTable = true := by native_decide
end DiskCovering.N12.Residual.Actual
