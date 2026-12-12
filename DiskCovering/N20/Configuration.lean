module

public import DiskCovering.N20.Root.Frame
meta import DiskCovering.N20.Root.Frame

@[expose] public section

/-! The canonical 20-disk configuration: radius and oriented centers. -/

namespace DiskCovering.N20

public noncomputable abbrev radius : ℝ := Root.radius
public noncomputable def centers : Fin 20 → Point := Root.centers

end DiskCovering.N20
