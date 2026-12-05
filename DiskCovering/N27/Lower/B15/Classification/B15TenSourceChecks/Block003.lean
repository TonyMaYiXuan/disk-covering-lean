module

public import DiskCovering.N27.Lower.B15.Classification.B15TenSourceChecks.Predicate
meta import DiskCovering.N27.Lower.B15.Classification.B15TenSourceChecks.Predicate

@[expose] public section

namespace DiskCovering.N27.Classification.B15TenSourceChecks.Block003
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Original indices [12288, 14767); padding is outside Fin 14767. -/
theorem checked : FiniteRangeCheck.check B15TenSourceChecks.gate 12288 4096 = true := by
  native_decide

end DiskCovering.N27.Classification.B15TenSourceChecks.Block003
