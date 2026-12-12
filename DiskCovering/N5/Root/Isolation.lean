module

public import DiskCovering.N5.Root.Polynomial
import Mathlib.Tactic.NormNum

namespace DiskCovering.N5.Root

/-- The degree-eight radius polynomial has a unique root in `[0.609, 0.610]`. -/
public theorem root_exists_unique :
    ∃! r : ℝ, r ∈ Set.Icc (0.609 : ℝ) 0.610 ∧ radiusPolynomial r = 0 := by
  refine ⟨radius, ⟨⟨le_trans (by norm_num) radius_isolated.1.le,
    le_trans radius_isolated.2.le (by norm_num)⟩, radius_isRoot⟩, ?_⟩
  intro x hx
  exact eq_radius_of_root hx.1 hx.2

end DiskCovering.N5.Root
