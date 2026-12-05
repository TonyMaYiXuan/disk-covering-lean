module

public import DiskCovering.Basic

namespace DiskCovering.N1

/-- The radius of the disk centered at the origin. -/
@[expose] public noncomputable def radius : ℝ := 1

/-- The center in the retained configuration. -/
@[expose] public def centers : Fin 1 → Point := fun _ => (0, 0)

/-- The exact formula for the optimal radius. -/
public theorem radius_eq : radius = 1 := rfl

end DiskCovering.N1
