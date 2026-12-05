module

public import DiskCovering.N27.Lower.B14.Residual.B14TenSupportChecks.Predicate
meta import DiskCovering.N27.Lower.B14.Residual.B14TenSupportChecks.Predicate

@[expose] public section

namespace DiskCovering.N27.Residual.B14TenSupportChecks.Block000
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Original indices [0, 64); padding is outside Fin 125. -/
theorem checked : FiniteRangeCheck.check B14TenSupportChecks.gate 0 64 = true := by
  native_decide

end DiskCovering.N27.Residual.B14TenSupportChecks.Block000
