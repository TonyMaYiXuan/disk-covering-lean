module

public import DiskCovering.Basic
import DiskCovering.N27.Root.Existence

namespace DiskCovering.N27

/-- The radius coordinate of the isolated root that defines the actual configuration. -/
public noncomputable def radius : ℝ := Root.exactRoot 4

end DiskCovering.N27
