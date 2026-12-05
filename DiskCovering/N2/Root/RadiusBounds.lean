module

public import DiskCovering.N2.Configuration
import Mathlib.Tactic.NormNum

namespace DiskCovering.N2

/-- The closed interval recorded for the optimal radius. -/
public theorem radius_bounds : 1 ≤ radius ∧ radius ≤ 1 := by
  norm_num [radius]

end DiskCovering.N2
