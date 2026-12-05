module

public import DiskCovering.Basic

namespace DiskCovering.N2

/-- The radius of each disk in the retained two-disk covering. -/
@[expose] public noncomputable def radius : ℝ := 1

/-- The retained centers are the origin and the point halfway along the positive horizontal axis. -/
@[expose] public noncomputable def centers : Fin 2 → Point :=
  fun i => if i = 0 then (0, 0) else (1 / 2, 0)

/-- The exact formula for the optimal radius. -/
public theorem radius_eq : radius = 1 := rfl

end DiskCovering.N2
