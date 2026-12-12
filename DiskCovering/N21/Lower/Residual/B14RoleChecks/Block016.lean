module

public import DiskCovering.N21.Lower.Residual.B14RoleChecks.Bucket
meta import DiskCovering.N21.Lower.Residual.B14RoleChecks.Bucket

@[expose] public section
namespace DiskCovering.N21.Lower.Residual.B14RoleChecks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16_checked : blockCheck 16 = true := by native_decide
end DiskCovering.N21.Lower.Residual.B14RoleChecks
