module

public import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.N27.Lower.B15.Classification.B15TenLayerData

@[expose] public section

namespace DiskCovering.N27.Classification.B15TenFrontChecks
open DiskCovering.N27.Residual

/-- The original actual predicate. Only its evaluation is batched. -/
def gate (i : Fin 2967) : Bool := B15TenAnnulus.formatBlock i && B15TenLayerData.table.frontCheck i

end DiskCovering.N27.Classification.B15TenFrontChecks
