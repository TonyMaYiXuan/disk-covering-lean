module

public import DiskCovering.N17.Root.Frame
meta import DiskCovering.N17.Root.Frame

@[expose] public section

/-! The canonical 17-disk configuration: radius and oriented centers. -/

namespace DiskCovering.N17

public noncomputable abbrev radius : ℝ := Root.radius
public noncomputable def centers : Fin 17 → Point := Root.centers

end DiskCovering.N17
