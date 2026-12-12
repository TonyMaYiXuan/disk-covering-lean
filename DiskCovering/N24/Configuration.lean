module

public import DiskCovering.N24.Root.Frame

@[expose] public section

namespace DiskCovering.N24

/-- The optimal covering radius for 24 disks. -/
noncomputable abbrev radius : ℝ := Root.radius

/-- The 24 centers realized at the isolated root. -/
noncomputable abbrev centers : Fin 24 → Point := Root.centers

end DiskCovering.N24
