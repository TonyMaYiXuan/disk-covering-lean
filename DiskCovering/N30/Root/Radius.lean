module

public import DiskCovering.Basic
public import DiskCovering.N30.Root.Isolation

namespace DiskCovering.N30.Root

/-- The radius coordinate of the isolated thirty-center model. -/
@[expose] public noncomputable def radius : ℝ := Root.exactRoot 15

end DiskCovering.N30.Root
