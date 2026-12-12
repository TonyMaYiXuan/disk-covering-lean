module

public import DiskCovering.N15.Root.Frame

@[expose] public section

namespace DiskCovering.N15

public noncomputable abbrev radius : ℝ := Root.radius

/-- Every public point is transported by this one fixed root-dependent
rotation.  The labels and the radius remain those of the same source root. -/
noncomputable def centers : Fin 15 → Point := Root.centersAt Root.rootPoint Root.rootPoint_spec

end DiskCovering.N15
