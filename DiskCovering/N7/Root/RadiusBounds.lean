module

public import DiskCovering.N7.Root.ExactRoot
import Mathlib.Tactic.NormNum

namespace DiskCovering.N7
open Root (radius)

/-- Closed bounds for the optimal radius with the exact atlas endpoints. -/
public theorem radius_bounds :
    0.5 ≤ radius ∧
      radius ≤ 0.5 := by
  norm_num [radius]

/-- The exact formula for the optimal radius. -/
public theorem radius_eq : radius = 1 / 2 :=
  rfl

/-- The optimal radius is strictly positive. -/
public theorem radius_pos : 0 < radius := by
  norm_num [radius]

end DiskCovering.N7
