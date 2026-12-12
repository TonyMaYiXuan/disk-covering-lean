module

public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Bucket
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Bucket

@[expose] public section
namespace DiskCovering.N21.Lower.Residual.B14SharedChecks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18_checked : blockCheck 18 = true := by native_decide
end DiskCovering.N21.Lower.Residual.B14SharedChecks
