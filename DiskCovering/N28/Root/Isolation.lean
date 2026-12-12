module

public import DiskCovering.N28.Root.Certificate

@[expose] public section

namespace DiskCovering.N28.Root

public theorem root_exists_unique : ∃! x : Vector, IsRoot x := exists_unique

end DiskCovering.N28.Root
