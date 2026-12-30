module

public import DiskCovering.N21.Lower.Residual.B13EarChecks
meta import DiskCovering.N21.Lower.Residual.B13EarChecks

@[expose] public section

namespace DiskCovering.N21.Lower.Residual.B13EarExclusion
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_block_4 : actualBlockCheck 4 = true := by
  native_decide
end DiskCovering.N21.Lower.Residual.B13EarExclusion
