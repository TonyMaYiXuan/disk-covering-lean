module

public import DiskCovering.N13.Root.Frame

@[expose] public section

namespace DiskCovering.N13

/-- The radius of the thirteen-center configuration. -/
noncomputable abbrev radius : ℝ := Root.radius

/-- The thirteen small-disk centers in the unit-disk normalization. -/
noncomputable def centers : Fin 13 → Point := fun i => Root.frame.apply (Root.sourceCenter i)

end DiskCovering.N13
