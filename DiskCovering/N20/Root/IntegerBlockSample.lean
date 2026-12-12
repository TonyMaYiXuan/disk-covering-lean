module

public import DiskCovering.N20.Root.IntegerBlockRuntime
meta import DiskCovering.N20.Root.IntegerBlockRuntime

@[expose] public section

/-! A few actual rows at both ends exercise the reusable block interface. -/
namespace DiskCovering.N20.Root.IntegerRuntime

def blockSample : Bool := ([0, 1, 2, 196, 197] : List (Fin 198)).all checkAt

theorem block_sample_checked : blockSample = true := by native_decide

end DiskCovering.N20.Root.IntegerRuntime
