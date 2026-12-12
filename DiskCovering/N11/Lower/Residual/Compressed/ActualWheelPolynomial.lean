module

public import DiskCovering.N11.Lower.Residual.Compressed.Data
meta import DiskCovering.N11.Lower.Residual.Compressed.Data
public import DiskCovering.N11.Lower.Residual.Compressed.WheelRuntime
meta import DiskCovering.N11.Lower.Residual.Compressed.WheelRuntime
public import DiskCovering.N11.Lower.Residual.Compressed.ActualPolynomialArrayCheck
meta import DiskCovering.N11.Lower.Residual.Compressed.ActualPolynomialArrayCheck

@[expose] public section

namespace DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
open DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressedData11 GraphData.ResidualCompressedData11 PolynomialData.ResidualCompressedData11
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem actualFlatWheelPolynomialGate :
    flatCheckPolynomialArrayAggregate actual.wheelGraph actual.wheelTable
      actual.wheelPolynomial = true := by native_decide

theorem actualWheelPolynomialGate :
    checkPolynomial actual.wheelGraph actual.wheelTable actual.wheelPolynomial = true :=
  checkPolynomial_true_of_arrayAggregateCheck _ _ _ actualFlatWheelPolynomialGate

end DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
