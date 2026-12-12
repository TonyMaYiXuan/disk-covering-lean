module

public import DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.Input

@[expose] public section

namespace DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.B10.ResidualCompressed11.Block001
open DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.ResidualCompressed11 (bucket10)
open DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11 (actualGraphBinding10At)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checked : Exact.Certificate.FiniteBucketCheck.check (List.finRange 17)
    bucket10 actualGraphBinding10At (1 : Fin 5) = true := by
  decide +kernel

end DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.B10.ResidualCompressed11.Block001
