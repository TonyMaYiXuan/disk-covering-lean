module

public import DiskCovering.N20.Root.Isolated

@[expose] public section

namespace DiskCovering.N20.Root

public theorem root_exists_unique : ∃! x : RootPoint, equations x.val = 0 := unique_root

end DiskCovering.N20.Root
