module

public import DiskCovering.N1.Configuration
import Mathlib.Tactic.NormNum

namespace DiskCovering.N1

/-- The exact formula for the optimal radius. -/
public theorem radius_eq : radius = 1 := rfl

/-- Positivity of the optimal radius. -/
public theorem radius_pos : 0 < radius := by
  norm_num [radius]

/-- The closed interval recorded for the optimal radius. -/
public theorem radius_bounds : 1 ≤ radius ∧ radius ≤ 1 := by
  norm_num [radius]

end DiskCovering.N1
