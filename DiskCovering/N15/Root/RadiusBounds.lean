module

public import DiskCovering.N15.Root.Radius
public import DiskCovering.N15.Root.Isolation
import Mathlib.Tactic.NormNum

namespace DiskCovering.N15
open Root (radius radius_nonneg radius_pos radius_sq)

/-- Positivity of the optimal covering radius. -/
public theorem radius_pos : 0 < radius := Root.radius_pos

/-- Closed bounds for the optimal radius with the exact atlas endpoints. -/
public theorem radius_bounds :
    0.31814293085926283635 ≤ radius ∧
      radius ≤ 0.31814293085926283636 := by
  obtain ⟨lower, upper⟩ := Root.rootPoint_in_tightBox 76
  have hlo : (0.31814293085926283635 : ℝ) ^ 2 <
      Root.midpoint 76 - 1 / (10 : ℝ) ^ 80 := by
    norm_num [Root.midpoint, Root.centerNumerators, Root.centerDenominator, List.getD]
  have hhi : Root.midpoint 76 + 1 / (10 : ℝ) ^ 80 <
      (0.31814293085926283636 : ℝ) ^ 2 := by
    norm_num [Root.midpoint, Root.centerNumerators, Root.centerDenominator, List.getD]
  constructor
  · apply le_of_lt
    apply (sq_lt_sq₀ (by norm_num) radius_nonneg).mp
    rw [radius_sq]
    exact hlo.trans_le lower
  · apply le_of_lt
    apply (sq_lt_sq₀ radius_nonneg (by norm_num)).mp
    rw [radius_sq]
    exact upper.trans_lt hhi

end DiskCovering.N15
