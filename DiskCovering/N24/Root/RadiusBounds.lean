module

public import DiskCovering.N24.Configuration
import all DiskCovering.N24.Configuration
import all DiskCovering.N24.Root.RationalData

namespace DiskCovering.N24

/-- Closed decimal bounds from the squared-radius coordinate of the certified box. -/
public theorem radius_bounds : 0.24530165016852390995 ≤ radius ∧
    radius ≤ 0.24530165016852390996 := by
  have low : (0.24530165016852390995 : ℚ)^2 ≤ Root.seed 23 - Root.boxRadius := by
    decide +kernel
  have high : Root.seed 23 + Root.boxRadius ≤ (0.24530165016852390996 : ℚ)^2 := by
    decide +kernel
  have lowR : (0.24530165016852390995 : ℝ)^2 ≤ (Root.seed 23 : ℝ) - (Root.boxRadius : ℝ) := by
    simpa only [Rat.cast_pow, Rat.cast_ofScientific, Rat.cast_sub] using (Rat.cast_le (K := ℝ)).2 low
  have highR : (Root.seed 23 : ℝ) + (Root.boxRadius : ℝ) ≤ (0.24530165016852390996 : ℝ)^2 := by
    simpa only [Rat.cast_pow, Rat.cast_ofScientific, Rat.cast_add] using (Rat.cast_le (K := ℝ)).2 high
  have box := Root.coordinate_bounds 23
  constructor
  · apply (sq_le_sq₀ (by norm_num) radius_pos.le).mp
    rw [radius_sq]
    exact lowR.trans box.1
  · apply (sq_le_sq₀ radius_pos.le (by norm_num)).mp
    rw [radius_sq]
    exact box.2.trans highR

end DiskCovering.N24
