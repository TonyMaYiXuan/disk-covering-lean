module

public import DiskCovering.N18.Configuration
public import DiskCovering.N18.Root.Isolation
import Mathlib.Tactic.NormNum

namespace DiskCovering.N18
open Root (radius_nonneg radius_sq)

/-- Positivity of the optimal radius for 18 disks. -/
public theorem radius_pos : 0 < radius := Root.radius_pos

/-- Closed bounds for the optimal radius with the exact atlas endpoints. -/
public theorem radius_bounds :
    0.29016771764056672911 ≤ radius ∧
      radius ≤ 0.29016771764056672912 := by
  have hlo : (0.29016771764056672911 : ℚ) ^ 2 <
      Root.x0Q Root.radiusIndex - Root.innerRadius := by decide +kernel
  have hhi : Root.x0Q Root.radiusIndex + Root.innerRadius <
      (0.29016771764056672912 : ℚ) ^ 2 := by decide +kernel
  have hloR : (0.29016771764056672911 : ℝ) ^ 2 <
      (Root.x0Q Root.radiusIndex : ℝ) - (Root.innerRadius : ℝ) := by
    simpa only [Rat.cast_pow, Rat.cast_ofScientific, Rat.cast_sub] using
      (Rat.cast_lt (K := ℝ)).2 hlo
  have hhiR : (Root.x0Q Root.radiusIndex : ℝ) + (Root.innerRadius : ℝ) <
      (0.29016771764056672912 : ℝ) ^ 2 := by
    simpa only [Rat.cast_pow, Rat.cast_ofScientific, Rat.cast_add] using
      (Rat.cast_lt (K := ℝ)).2 hhi
  obtain ⟨lower, upper⟩ := Root.coordinate_bounds Root.radiusIndex
  constructor
  · apply le_of_lt
    apply (sq_lt_sq₀ (by norm_num) radius_nonneg).mp
    rw [radius_sq]
    exact hloR.trans_le lower
  · apply le_of_lt
    apply (sq_lt_sq₀ radius_nonneg (by norm_num)).mp
    rw [radius_sq]
    exact upper.trans_lt hhiR

end DiskCovering.N18
