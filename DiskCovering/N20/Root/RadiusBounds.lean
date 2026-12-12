module

public import DiskCovering.N20.Configuration
public import DiskCovering.N20.Root.Isolation
import Mathlib.Tactic.NormNum

namespace DiskCovering.N20

/-- Positivity of the optimal radius for 20 disks. -/
public theorem radius_pos : 0 < radius := Root.radius_pos

/-- Closed bounds for the optimal radius with the exact atlas endpoints. -/
public theorem radius_bounds :
    0.27084817843997736519 ≤ radius ∧
    radius ≤ 0.27084817843997736520 := by
  constructor
  · apply le_trans _ Root.radius_lower.le
    norm_num [Root.radiusLowerQ]
  · apply le_trans Root.radius_upper.le
    norm_num [Root.radiusUpperQ]

end DiskCovering.N20
