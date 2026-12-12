module

public import DiskCovering.N14.Root.Isolation
import Mathlib.Tactic.NormNum

namespace DiskCovering.N14
open Root (radius)

/-- Positivity of the optimal covering radius. -/
public theorem radius_pos : 0 < radius := Root.radius_pos

/-- Closed bounds for the optimal radius with the exact atlas endpoints. -/
public theorem radius_bounds :
    0.33173203427623412255 ≤ radius ∧
      radius ≤ 0.33173203427623412256 := by
  constructor
  · exact (by norm_num [Root.Input.radiusLo] : (0.33173203427623412255 : ℝ) ≤ (Root.Input.radiusLo : ℝ)).trans
      Root.radius_isRadius.1.le
  · exact Root.radius_isRadius.2.1.le.trans (by norm_num [Root.Input.radiusHi])

end DiskCovering.N14
