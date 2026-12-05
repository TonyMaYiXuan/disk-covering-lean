module

public import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.N27.Lower.B14.Residual.B14TenSupportCensusData

@[expose] public section

namespace DiskCovering.N27.Residual.B14TenSupportChecks
open DiskCovering.N27.Residual

/-- The original actual predicate. Only its evaluation is batched. -/
def gate (i : Fin 125) : Bool := B14TenSupportCensus.table.blockCheck i

end DiskCovering.N27.Residual.B14TenSupportChecks
