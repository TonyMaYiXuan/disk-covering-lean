module

public import DiskCovering.Basic
public import DiskCovering.N30.Root.Radius

namespace DiskCovering.N30

/-- The radius of the thirty-center configuration. -/
public noncomputable abbrev radius : ℝ := Root.radius

/-- The thirty centers belonging to the isolated configuration. -/
@[expose] public noncomputable def centers : Fin 30 → Point := Root.Inputs.centersAt Root.exactRoot

end DiskCovering.N30
