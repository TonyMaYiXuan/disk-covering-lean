module

public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Predicate
meta import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Predicate

@[expose] public section

namespace DiskCovering.N27.Residual.B15TenSupportChecks.Block032
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Original indices [2048, 2112); padding is outside Fin 2401. -/
theorem checked : FiniteRangeCheck.check B15TenSupportChecks.gate 2048 64 = true := by
  native_decide

end DiskCovering.N27.Residual.B15TenSupportChecks.Block032
