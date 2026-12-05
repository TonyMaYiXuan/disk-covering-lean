module

public import DiskCovering.N11.Root.RootQuadraticTraceFiniteBase
meta import DiskCovering.N11.Root.RootQuadraticTraceFiniteBase

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace DiskCovering.N11.RootDualClosureActual11

open DiskCovering.N11.RootQuadraticTrace11

theorem actual_source_binding_gate : sourcePolynomialBindingCheck = true := by
  native_decide


end DiskCovering.N11.RootDualClosureActual11
