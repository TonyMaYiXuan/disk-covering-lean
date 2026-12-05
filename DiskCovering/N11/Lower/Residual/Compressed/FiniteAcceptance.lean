module

public import DiskCovering.N11.Lower.Residual.Compressed.GateInterface
public import DiskCovering.N11.Lower.Residual.Compressed.ActualGraphGate
public import DiskCovering.N11.Lower.Residual.Compressed.ActualPolynomialGate

@[expose] public section

namespace DiskCovering.N11.ProofTasks
open DiskCovering.N11.ResidualCompressed11

/-- Complete actual finite acceptance, independent of continuous soundness. -/
theorem residualFiniteChecks : FixedChecks :=
  ⟨actualGraphGate, actualPolynomialGate⟩

end DiskCovering.N11.ProofTasks
