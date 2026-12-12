module

public import DiskCovering.N11.Lower.Residual.Compressed.GraphSlotChecks

@[expose] public section

namespace DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem actualGraphSlotBindingWheel : actualGraphBindingWheel = true := by decide +kernel

end DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
