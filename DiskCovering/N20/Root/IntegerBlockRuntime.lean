module

public import DiskCovering.N20.Root.IntegerRuntime

@[expose] public section

namespace DiskCovering.N20.Root.IntegerRuntime

/-- The row predicate of the original complete integer check. -/
abbrev checkAt : Fin 198 → Bool := prepare.rowBounds

end DiskCovering.N20.Root.IntegerRuntime
