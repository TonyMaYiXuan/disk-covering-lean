module

public import DiskCovering.N11.Root.Isolation
import Mathlib.Tactic.NormNum

namespace DiskCovering.N11
open Root (denominator lower lowerNumerator radius radius_in_interval radius_positive upper upperNumerator)

/-- Positivity of the optimal covering radius. -/
public theorem radius_pos : 0 < radius := radius_positive

/-- Closed bounds for the optimal radius with the exact atlas endpoints. -/
public theorem radius_bounds :
    0.37998385311983868972 ≤ radius ∧
      radius ≤ 0.37998385311983868973 := by
  have hlo : (0.37998385311983868972 : ℝ) ≤ lower := by
    norm_num [lower, lowerNumerator, denominator]
  have hhi : upper ≤ (0.37998385311983868973 : ℝ) := by
    norm_num [upper, upperNumerator, denominator]
  exact ⟨hlo.trans radius_in_interval.1, radius_in_interval.2.trans hhi⟩

end DiskCovering.N11
