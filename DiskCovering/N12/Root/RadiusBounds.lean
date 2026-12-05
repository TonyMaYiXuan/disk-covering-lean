module

public import DiskCovering.N12.Root.Radius
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N12

/-- Closed bounds for the optimal radius with the exact atlas endpoints. -/
public theorem radius_bounds :
    0.36110296374450864411 ≤ radius ∧
      radius ≤ 0.36110296374450864412 := by
  constructor
  · apply le_of_lt
    apply below_radius_of_positive (by norm_num [radiusLower, radiusUpper, Set.mem_Icc])
    norm_num [radiusCoeffs, IntervalHorner.eval]
  · apply le_of_lt
    apply above_radius_of_negative (by norm_num [radiusLower, radiusUpper, Set.mem_Icc])
    norm_num [radiusCoeffs, IntervalHorner.eval]

end DiskCovering.N12
