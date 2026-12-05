module

public import DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.Input

@[expose] public section

namespace DiskCovering.N11.ResidualCompressed11.GraphSlotBindings.B10.Block004

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checked : FiniteBucketCheck.check (List.finRange 17)
    bucket10 actualGraphBinding10At (4 : Fin 5) = true := by
  decide +kernel

end DiskCovering.N11.ResidualCompressed11.GraphSlotBindings.B10.Block004
