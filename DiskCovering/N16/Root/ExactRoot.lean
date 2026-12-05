module

public import DiskCovering.N16.Root.ImportAdapter

@[expose] public section

namespace DiskCovering.N16.Root

/-- The old inverse-radius input is an adapter for the small-radius target. -/
theorem ExactRoot.import_scale (root : ExactRoot) : root.R = 1/root.radius := by
  simp [ExactRoot.radius]

end DiskCovering.N16.Root
