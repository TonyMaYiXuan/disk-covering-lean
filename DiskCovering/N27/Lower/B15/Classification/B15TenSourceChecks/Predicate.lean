module

public import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.N27.Lower.B15.Classification.B15TenLayerData

@[expose] public section

namespace DiskCovering.N27.Classification.B15TenSourceChecks
open DiskCovering.N27.Residual

/-- The original actual predicate. Only its evaluation is batched. -/
def gate (i : Fin 14767) : Bool := (B15TenLayerData.table.source i).check B15TenLayerData.table.paths

end DiskCovering.N27.Classification.B15TenSourceChecks
