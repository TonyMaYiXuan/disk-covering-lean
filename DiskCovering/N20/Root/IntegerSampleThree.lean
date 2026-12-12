module

public import DiskCovering.N20.Root.IntegerRuntime
meta import DiskCovering.N20.Root.IntegerRuntime

@[expose] public section

/-! Three actual rows share one preparation. This is a performance and finite
arithmetic sample, not equivalence to the rational checker. -/
namespace DiskCovering.N20.Root.IntegerRuntime

def sampleThree : Bool :=
  let prepared := prepare
  prepared.rowBounds 0 && prepared.rowBounds 99 && prepared.rowBounds 197

theorem sample_three_checked : sampleThree = true := by native_decide

end DiskCovering.N20.Root.IntegerRuntime
