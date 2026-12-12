module

public import DiskCovering.N9.Configuration

/-!
Actual 9-disk upper construction, specialized to the same radius defined by
Root/ExactRoot. No radius equation or boundary-covering premise is assumed.
-/

namespace DiskCovering.N9
open Root (radius_coarse_bounds radius_ring_relation)
noncomputable section

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 9 centers radius := by
  have hr0 : 0 ≤ radius := by linarith [radius_coarse_bounds.1]
  have hr1 : radius < 1 := by linarith [radius_coarse_bounds.2]
  exact Geometry.Wheel.RegularWheel.regularWheel_covers (by norm_num : 2 ≤ 8) hr0 hr1 radius_ring_relation

end
end DiskCovering.N9
