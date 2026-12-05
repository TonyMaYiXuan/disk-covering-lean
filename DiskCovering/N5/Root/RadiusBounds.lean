module

public import DiskCovering.N5.Root.Polynomial
import Mathlib.Tactic.NormNum

namespace DiskCovering.N5

/-- Closed 20-decimal-place bounds for the optimal radius. -/
public theorem radius_bounds :
    0.60938286408070965467 ≤ radius ∧
      radius ≤ 0.60938286408070965468 := by
  exact ⟨le_trans (by norm_num) radius_isolated.1.le,
    le_trans radius_isolated.2.le (by norm_num)⟩

end DiskCovering.N5
