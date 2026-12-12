module

public import DiskCovering.N6.Root.Definition

namespace DiskCovering.N6.Root

/-- Existence and uniqueness of the stationary root inside the retained box. -/
public theorem root_exists_unique :
    ∃! p : Point3, InRootBox p ∧ rootSystem p = 0 :=
  stationary_root_exists_unique

end DiskCovering.N6.Root
