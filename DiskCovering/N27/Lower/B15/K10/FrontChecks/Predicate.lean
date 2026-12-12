module

public import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.N27.Lower.B15.K10.LayerData

@[expose] public section

namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks
open DiskCovering.N27.Lower.Residual

/-- The original actual predicate. Only its evaluation is batched. -/
def gate (i : Fin 2967) : Bool := Elimination.Residual.B15TenAnnulus.formatBlock i && DiskCovering.N27.Lower.B15.K10.Classification.B15TenLayerData.table.frontCheck i

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks
