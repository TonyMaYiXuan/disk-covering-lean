module

public import DiskCovering.N16.Root.Definition

@[expose] public section

namespace DiskCovering.N16.Root
open DiskCovering.N16.Root.Circuit

/-- Existence and uniqueness of the stationary parameter pair in the certified box. -/
public theorem root_exists_unique :
    ∃! p : Point, InRootBox p.1 p.2 ∧ Stationary p.1 p.2 :=
  stationary_pair_exists_unique

end DiskCovering.N16.Root
