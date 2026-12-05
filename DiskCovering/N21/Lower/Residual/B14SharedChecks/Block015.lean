module

public import DiskCovering.N21.Lower.Residual.B14SharedChecks
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks

@[expose] public section
namespace DiskCovering.N21.Residual.B14SharedChecks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15_checked : blockCheck 15 = true := by native_decide
end DiskCovering.N21.Residual.B14SharedChecks
