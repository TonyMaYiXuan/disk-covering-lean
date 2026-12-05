module

public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.CheckRange
meta import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.CheckRange

@[expose] public section

namespace DiskCovering.N27.Classification.B15TenFrontChecks.Block031
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Original indices [1984, 2048); padding is outside Fin 2967. -/
theorem checked : FiniteRangeCheck.check B15TenFrontChecks.gate 1984 64 = true := by
  rw [← B15TenFrontChecks.checkRange_eq]
  native_decide

end DiskCovering.N27.Classification.B15TenFrontChecks.Block031
