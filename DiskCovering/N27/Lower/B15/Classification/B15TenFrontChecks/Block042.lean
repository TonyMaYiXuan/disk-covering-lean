module

public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.CheckRange
meta import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.CheckRange

@[expose] public section

namespace DiskCovering.N27.Classification.B15TenFrontChecks.Block042
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Original indices [2688, 2752); padding is outside Fin 2967. -/
theorem checked : FiniteRangeCheck.check B15TenFrontChecks.gate 2688 64 = true := by
  rw [← B15TenFrontChecks.checkRange_eq]
  native_decide

end DiskCovering.N27.Classification.B15TenFrontChecks.Block042
