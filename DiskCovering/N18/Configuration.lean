module

public import DiskCovering.N18.Root.Frame
meta import DiskCovering.N18.Root.Frame

@[expose] public section

/-! The canonical 18-disk configuration: radius and oriented centers. -/

namespace DiskCovering.N18

public noncomputable abbrev radius : ℝ := Root.radius
public noncomputable def centers : Fin 18 → Point := Root.centers

end DiskCovering.N18
