module

public import DiskCovering.N21.Root.Frame

@[expose] public section

/-! The canonical 21-disk configuration: radius and physical centers. -/

namespace DiskCovering.N21

public noncomputable abbrev radius : ℝ := Root.radius
public noncomputable abbrev centers : Fin 21 → Point := Root.centers

end DiskCovering.N21
