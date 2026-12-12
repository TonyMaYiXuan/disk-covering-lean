module

public import DiskCovering.Basic
public import DiskCovering.N27.Root.Existence
public import DiskCovering.N27.Upper.CenterFormula

@[expose] public section

namespace DiskCovering.N27
open Upper (centersAt)

noncomputable abbrev radius : ℝ := Root.radius

/-- The 27 centers evaluated at the isolated root used by the optimal radius. -/
noncomputable abbrev centers : Fin 27 → Point := centersAt Root.exactRoot

end DiskCovering.N27
