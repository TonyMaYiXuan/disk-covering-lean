module

public import DiskCovering.N11.Lower.Residual.Compressed.Data

@[expose] public section

namespace DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
open DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressedData11 GraphData.ResidualCompressedData11 PolynomialData.ResidualCompressedData11
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem actualWheelTableGate : checkScalarTable actual.wheelTable = true := by decide +kernel
end DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
