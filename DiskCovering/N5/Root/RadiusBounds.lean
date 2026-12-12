module

public import DiskCovering.N5.Root.Isolation
import Mathlib.Tactic.NormNum

namespace DiskCovering.N5
open Root (radius radius_isolated)

/-- Closed 20-decimal-place bounds for the optimal radius. -/
public theorem radius_bounds :
    0.60938286408070965467 ≤ radius ∧
      radius ≤ 0.60938286408070965468 := by
  exact ⟨le_trans (by norm_num) radius_isolated.1.le,
    le_trans radius_isolated.2.le (by norm_num)⟩

/-- The optimal radius is strictly positive. -/
public theorem radius_pos : 0 < radius :=
  lt_trans (by norm_num) radius_isolated.1

end DiskCovering.N5
