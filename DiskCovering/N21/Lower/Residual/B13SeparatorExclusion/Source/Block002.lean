module

public import DiskCovering.N21.Lower.Residual.B13SeparatorChecks
meta import DiskCovering.N21.Lower.Residual.B13SeparatorChecks

@[expose] public section

namespace DiskCovering.N21.Lower.Residual.B13SeparatorExclusion.Source
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_block_2 : sourceBlockCheck 2 = true := by
  native_decide
end DiskCovering.N21.Lower.Residual.B13SeparatorExclusion.Source
