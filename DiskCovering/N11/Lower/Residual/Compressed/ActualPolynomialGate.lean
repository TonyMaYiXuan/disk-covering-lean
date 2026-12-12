module

public import DiskCovering.N11.Lower.Residual.Compressed.ActualPolynomialTable9
public import DiskCovering.N11.Lower.Residual.Compressed.ActualOrdinaryPolynomial
public import DiskCovering.N11.Lower.Residual.Compressed.ActualPolynomialTable10
public import DiskCovering.N11.Lower.Residual.Compressed.ActualPolynomialTableWheel
public import DiskCovering.N11.Lower.Residual.Compressed.ActualWheelPolynomial

@[expose] public section

namespace DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
open DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressedData11 GraphData.ResidualCompressedData11 PolynomialData.ResidualCompressedData11
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem actualPolynomialGate : checkActualPolynomials actual = true := by
  have h9 := actualPolynomial9All
  have h10 := actualPolynomial10All
  have h9b : decide (∀ k, checkPolynomial (actual.ordinary9 k).graph actual.table9
      (actual.ordinary9 k).polynomial = true) = true := by
    simpa only [decide_eq_true_eq] using h9
  have h10b : decide (∀ k, checkPolynomial (actual.ordinary10 k).graph actual.table10
      (actual.ordinary10 k).polynomial = true) = true := by
    simpa only [decide_eq_true_eq] using h10
  simp [checkActualPolynomials, actualTable9Gate, actualTable10Gate, actualWheelTableGate,
    h9b, h10b, actualWheelPolynomialGate]

end DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
