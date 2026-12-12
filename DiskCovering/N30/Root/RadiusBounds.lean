module

public import DiskCovering.N30.Configuration
import DiskCovering.N30.Root.Comparison

namespace DiskCovering.N30
open Root (rootLowerQ rootUpperQ root_bounds_strict)

public theorem radius_pos : 0 < radius := Root.radius_pos

/-- Closed decimal bounds from the certified radius coordinate. -/
public theorem radius_bounds : 0.21803943134179367854 ≤ radius ∧
    radius ≤ 0.21803943134179367855 := by
  have hl : (0.21803943134179367854 : ℝ) ≤ (rootLowerQ : ℝ) := by norm_num [rootLowerQ]
  have hu : (rootUpperQ : ℝ) ≤ (0.21803943134179367855 : ℝ) := by norm_num [rootUpperQ]
  exact ⟨hl.trans root_bounds_strict.1.le, root_bounds_strict.2.le.trans hu⟩

end DiskCovering.N30
