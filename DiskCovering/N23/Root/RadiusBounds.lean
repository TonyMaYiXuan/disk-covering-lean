module

public import DiskCovering.N23.Configuration
import DiskCovering.N23.Root.Isolation
import DiskCovering.N23.Root.Definition

namespace DiskCovering.N23

/-- The optimal radius for 23 disks is strictly positive. -/
public theorem radius_pos : 0 < radius := Root.radius_pos

/-- Closed bounds for the optimal radius with the exact atlas endpoints. -/
public theorem radius_bounds :
    0.24995377658605018325 ≤ radius ∧
      radius ≤ 0.24995377658605018326 := by
  have hlo : (0.24995377658605018325 : ℚ) <
      Root.midpointQ 0 - Root.widthQ := by decide +kernel
  have hhi : Root.midpointQ 0 + Root.widthQ <
      (0.24995377658605018326 : ℚ) := by decide +kernel
  have hloR : (0.24995377658605018325 : ℝ) <
      Root.midpoint 0 - Root.halfWidth := by
    simpa only [Root.midpoint, Root.halfWidth, Rat.cast_ofScientific, Rat.cast_sub]
      using (Rat.cast_lt (K := ℝ)).2 hlo
  have hhiR : Root.midpoint 0 + Root.halfWidth <
      (0.24995377658605018326 : ℝ) := by
    simpa only [Root.midpoint, Root.halfWidth, Rat.cast_ofScientific, Rat.cast_add]
      using (Rat.cast_lt (K := ℝ)).2 hhi
  change _ ≤ Root.exactRoot 0 ∧ Root.exactRoot 0 ≤ _
  obtain ⟨lower, upper⟩ := abs_le.mp (Root.exactRoot_isRoot.1 0)
  constructor
  · linarith only [lower, hloR]
  · linarith only [upper, hhiR]

end DiskCovering.N23
