module

public import DiskCovering.N28.Configuration
public import DiskCovering.N28.Root.Isolation

namespace DiskCovering.N28

public theorem radius_pos : 0 < radius := Root.radius_pos

/-- Closed decimal bounds for the radius coordinate of the certified root. -/
public theorem radius_bounds :
    0.22572499119034885346 ≤ radius ∧
      radius ≤ 0.22572499119034885347 := by
  have hlo : (0.22572499119034885346 : ℚ) ≤ Root.rootLowerQ := by
    decide +kernel
  have hhi : Root.rootUpperQ ≤ (0.22572499119034885347 : ℚ) := by
    decide +kernel
  have hloR : (0.22572499119034885346 : ℝ) ≤ (Root.rootLowerQ : ℝ) := by
    simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).2 hlo
  have hhiR : (Root.rootUpperQ : ℝ) ≤ (0.22572499119034885347 : ℝ) := by
    simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).2 hhi
  exact ⟨hloR.trans Root.radius_bracket.1.le, Root.radius_bracket.2.le.trans hhiR⟩

end DiskCovering.N28
