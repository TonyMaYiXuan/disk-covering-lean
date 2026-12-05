module

public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Predicate
meta import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Predicate

@[expose] public section

namespace DiskCovering.N27.Residual.B15TenSupportChecks.Block014
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Original indices [896, 960); padding is outside Fin 2401. -/
theorem checked : FiniteRangeCheck.check B15TenSupportChecks.gate 896 64 = true := by
  native_decide

end DiskCovering.N27.Residual.B15TenSupportChecks.Block014
