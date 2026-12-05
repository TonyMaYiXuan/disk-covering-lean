module

public import DiskCovering.N20.Root.IntegerBoth
public import DiskCovering.N20.Root.IntegerBlockRuntime

@[expose] public section

namespace DiskCovering.N20.Root.IntegerRuntime

/-- The original complete integer check from the same 198 checked rows. -/
theorem checkInteger_of_rows (checked : ∀ i, checkAt i = true) : checkInteger = true :=
  List.all_eq_true.mpr fun i _ => checked i

end DiskCovering.N20.Root.IntegerRuntime
