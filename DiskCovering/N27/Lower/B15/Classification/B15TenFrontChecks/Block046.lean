module

public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Predicate
meta import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Predicate

@[expose] public section

namespace DiskCovering.N27.Classification.B15TenFrontChecks.Block046
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Original indices [2944, 2967); padding is outside Fin 2967. -/
theorem checked : FiniteRangeCheck.check B15TenFrontChecks.gate 2944 64 = true := by
  native_decide

end DiskCovering.N27.Classification.B15TenFrontChecks.Block046
