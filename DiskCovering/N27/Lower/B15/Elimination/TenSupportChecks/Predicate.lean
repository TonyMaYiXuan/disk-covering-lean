module

public import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.N27.Lower.B15.Elimination.TenSupportCensusData

@[expose] public section

namespace DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks
open DiskCovering.N27.Lower.Residual

/-- The original actual predicate. Only its evaluation is batched. -/
def gate (i : Fin 2401) : Bool := DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenSupportCensus.table.blockCheck i

end DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks
