module

public import DiskCovering.N29.Configuration
import DiskCovering.N29.Root.Input

namespace DiskCovering.N29

public theorem radius_pos : 0 < radius := radius_pos_lt_cap.1

/-- Closed bounds obtained from the radius coordinate of the certified root box. -/
public theorem radius_bounds :
    0.22166769535578411439 ≤ radius ∧
      radius ≤ 0.22166769535578411440 := by
  have hlo : (0.22166769535578411439 : ℚ) ≤
      (Root.coordBox 29).lo := by decide +kernel
  have hhi : (Root.coordBox 29).hi ≤
      (0.22166769535578411440 : ℚ) := by decide +kernel
  have hloR : (0.22166769535578411439 : ℝ) ≤
      ((Root.coordBox 29).lo : ℝ) := by
    simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).2 hlo
  have hhiR : ((Root.coordBox 29).hi : ℝ) ≤
      (0.22166769535578411440 : ℝ) := by
    simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).2 hhi
  have h : ((Root.coordBox 29).lo : ℝ) ≤ radius ∧
      radius ≤ ((Root.coordBox 29).hi : ℝ) := exactRoot_spec.1 29
  exact ⟨hloR.trans h.1, h.2.trans hhiR⟩

end DiskCovering.N29
