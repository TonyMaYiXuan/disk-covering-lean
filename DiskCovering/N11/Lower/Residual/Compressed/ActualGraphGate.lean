module

public import DiskCovering.N11.Lower.Residual.Compressed.ActualGraphArithmetic
public import DiskCovering.N11.Lower.Residual.Compressed.ActualGraphSlotBindings

@[expose] public section

namespace DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
open DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressedData11 GraphData.ResidualCompressedData11 PolynomialData.ResidualCompressedData11

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Native evaluation of the original graph/Gram checker on every actual
residual graph and its binding to the retained original slots. -/
theorem actualGraphGate : checkActualGraphs actual = true := by
  rw [← DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressedGraphInputs11.check_binding, Bool.and_eq_true]
  exact ⟨actualGraphArithmetic, actualGraphSlotBindings⟩


end DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
