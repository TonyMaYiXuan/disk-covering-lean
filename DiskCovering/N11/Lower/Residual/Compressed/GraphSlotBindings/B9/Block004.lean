module

public import DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.Input

@[expose] public section

namespace DiskCovering.N11.ResidualCompressed11.GraphSlotBindings.B9.Block004

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checked : FiniteBucketCheck.check (List.finRange 33)
    bucket9 actualGraphBinding9At (4 : Fin 12) = true := by
  decide +kernel

end DiskCovering.N11.ResidualCompressed11.GraphSlotBindings.B9.Block004
