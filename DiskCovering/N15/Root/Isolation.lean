module

public import DiskCovering.N15.Root.ContractionSoundness

@[expose] public section

namespace DiskCovering.N15.Root

/-- Existence and uniqueness of the 148-dimensional root vector in the certified box. -/
public theorem root_exists_unique : ∃! z : Vector, RootSpec z :=
  actual_root_exists_unique

end DiskCovering.N15.Root
