module

public import DiskCovering.N21.Root.Actual

@[expose] public section

namespace DiskCovering.N21.Root

public theorem root_exists_unique : ∃! z : Vector, RootSpec z :=
  existsUnique_root

end DiskCovering.N21.Root
