module

public import DiskCovering.N21.Configuration
public import DiskCovering.N21.Root.Isolation
import Mathlib.Tactic.Linarith

namespace DiskCovering.N21

/-- Positivity of the optimal radius for 21 disks. -/
public theorem radius_pos : 0 < radius := Root.radius_positive

/-- Closed bounds for the optimal radius with the exact atlas endpoints. -/
public theorem radius_bounds :
    0.26284507240358458065 ≤ radius ∧
      radius ≤ 0.26284507240358458066 := by
  have hlo : (0.26284507240358458065 : ℚ) <
      Root.seed 20 - Root.boxRadius := by decide +kernel
  have hhi : Root.seed 20 + Root.boxRadius <
      (0.26284507240358458066 : ℚ) := by decide +kernel
  have hloR : (0.26284507240358458065 : ℝ) <
      (Root.seed 20 : ℝ) - (Root.boxRadius : ℝ) := by
    simpa only [Rat.cast_ofScientific, Rat.cast_sub] using (Rat.cast_lt (K := ℝ)).2 hlo
  have hhiR : (Root.seed 20 : ℝ) + (Root.boxRadius : ℝ) <
      (0.26284507240358458066 : ℝ) := by
    simpa only [Rat.cast_ofScientific, Rat.cast_add] using (Rat.cast_lt (K := ℝ)).2 hhi
  change _ ≤ Root.exactRoot 20 ∧ Root.exactRoot 20 ≤ _
  obtain ⟨lower, upper⟩ := abs_le.mp (Root.coordinate_bound Root.exactRoot_spec 20)
  constructor
  · linarith only [lower, hloR]
  · linarith only [upper, hhiR]

end DiskCovering.N21
