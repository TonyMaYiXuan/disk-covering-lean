module

public import DiskCovering.N18.Root.Definition

@[expose] public section

namespace DiskCovering.N18.Root

public theorem root_exists_unique : ∃! x : Box x0 (innerRadius : ℝ), F x.val = 0 :=
  exists_unique_zero_in_box inner_box_check

end DiskCovering.N18.Root
