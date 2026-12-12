module

public import DiskCovering.N17.Configuration
public import DiskCovering.N17.Root.Isolation
import Mathlib.Tactic.NormNum

namespace DiskCovering.N17

/-- Positivity of the optimal radius for 17 disks. -/
public theorem radius_pos : 0 < radius := Root.radius_positive

/-- Closed bounds for the optimal radius with the exact atlas endpoints. -/
public theorem radius_bounds :
    0.29853158925642805986 ≤ radius ∧
      radius ≤ 0.29853158925642805987 := by
  obtain ⟨lower, upper⟩ := Root.coordinate_bounds Root.exactRoot_specification 42
  have hlo : (0.29853158925642805986 : ℝ) ^ 2 <
      Root.center 42 - Root.boxRadius := by
    norm_num [Root.center, Root.centerNumerator, Root.centerDenominator,
      Root.boxRadius, Root.boxNumerator, Root.boxDenominator]
  have hhi : Root.center 42 + Root.boxRadius <
      (0.29853158925642805987 : ℝ) ^ 2 := by
    norm_num [Root.center, Root.centerNumerator, Root.centerDenominator,
      Root.boxRadius, Root.boxNumerator, Root.boxDenominator]
  constructor
  · apply le_of_lt
    apply (sq_lt_sq₀ (by norm_num) Root.radius_nonneg).mp
    rw [Root.radius_squared]
    exact hlo.trans_le lower
  · apply le_of_lt
    apply (sq_lt_sq₀ Root.radius_nonneg (by norm_num)).mp
    rw [Root.radius_squared]
    exact upper.trans_lt hhi

end DiskCovering.N17
