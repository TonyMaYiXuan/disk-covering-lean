module

public import DiskCovering.N6.Root.Isolation
import Mathlib.Tactic.NormNum

namespace DiskCovering.N6
open Root (boxRadius exactRoot exactRoot_mem rCenter radius rootLower rootUpper)

/-- Closed bounds for the optimal radius with the exact atlas endpoints. -/
public theorem radius_bounds :
    0.55590521141658870482 ≤ radius ∧
      radius ≤ 0.55590521141658870483 := by
  change _ ≤ exactRoot.2 ∧ exactRoot.2 ≤ _
  obtain ⟨lower, upper⟩ := exactRoot_mem.2.2.2.2
  constructor
  · exact (by norm_num [rootLower, rCenter, boxRadius] :
      (0.55590521141658870482 : ℝ) ≤ rootLower.2).trans lower
  · exact upper.trans (by norm_num [rootUpper, rCenter, boxRadius])

/-- The optimal radius is strictly positive. -/
public theorem radius_pos : 0 < radius :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 0.55590521141658870482) radius_bounds.1

end DiskCovering.N6
