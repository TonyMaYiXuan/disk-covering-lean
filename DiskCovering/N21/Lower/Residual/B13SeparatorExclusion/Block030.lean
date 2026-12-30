module

public import DiskCovering.N21.Lower.Residual.B13SeparatorChecks
meta import DiskCovering.N21.Lower.Residual.B13SeparatorChecks

@[expose] public section

namespace DiskCovering.N21.Lower.Residual.B13SeparatorExclusion
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_block_30 : actualBlockCheck 30 = true := by
  native_decide
end DiskCovering.N21.Lower.Residual.B13SeparatorExclusion
