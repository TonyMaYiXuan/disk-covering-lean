module

public import DiskCovering.N27.Configuration
import DiskCovering.N27.Root.Radius
public import DiskCovering.N27.Root.Isolation

namespace DiskCovering.N27

public theorem radius_pos : 0 < radius := Root.radius_pos

/-- Closed bounds obtained from the radius coordinate of the certified root box. -/
public theorem radius_bounds : 0.23079558957419143670 ≤ radius ∧
    radius ≤ 0.23079558957419143671 := by
  have hlo : (0.23079558957419143670 : ℚ) ≤ (Root.inputBounds 4).lo := by
    decide +kernel
  have hhi : (Root.inputBounds 4).hi ≤ (0.23079558957419143671 : ℚ) := by
    decide +kernel
  have hloR : (0.23079558957419143670 : ℝ) ≤ ((Root.inputBounds 4).lo : ℝ) := by
    simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).2 hlo
  have hhiR : ((Root.inputBounds 4).hi : ℝ) ≤ (0.23079558957419143671 : ℝ) := by
    simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).2 hhi
  have h := Root.exactRoot_isRoot.mem 4
  exact ⟨hloR.trans h.1, h.2.trans hhiR⟩

end DiskCovering.N27
