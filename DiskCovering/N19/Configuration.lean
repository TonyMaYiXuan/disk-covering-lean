module

public import DiskCovering.N19.Root.Frame

@[expose] public section

/-! The canonical 19-disk configuration: radius and oriented centers. -/

namespace DiskCovering.N19

public noncomputable abbrev radius : ℝ := Root.radius
public noncomputable def centers : Fin 19 → Point := Root.centers

end DiskCovering.N19
