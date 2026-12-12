module

public import DiskCovering.N22.Root.Frame

@[expose] public section

/-! The canonical 22-disk configuration: radius and symmetric lattice centers. -/

namespace DiskCovering.N22

public noncomputable abbrev radius : ℝ := Root.radius
public noncomputable def centers : Fin 22 → Point := Root.centers

end DiskCovering.N22
