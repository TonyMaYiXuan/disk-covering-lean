module

public import DiskCovering.N13.Root.Existence

@[expose] public section

namespace DiskCovering.N13.Root

/-- Existence and uniqueness of the root system solution in the certified box. -/
public theorem root_exists_unique :
    ∃! x : Index → ℝ, x ∈ Metric.closedBall midpoint (boxWidth : ℝ) ∧ system x = 0 :=
  existsUniqueRoot

end DiskCovering.N13.Root
