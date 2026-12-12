module

public import DiskCovering.N11.Lower.Residual.Compressed.GraphInputs
meta import DiskCovering.N11.Lower.Residual.Compressed.GraphInputs

@[expose] public section

namespace DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem actualGraphArithmetic : DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressedGraphInputs11.checkArithmetic = true := by
  native_decide
end DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
