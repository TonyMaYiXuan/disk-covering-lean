module

public import DiskCovering.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Fixed rational comparison constants for the actual 27-disk input.
`upperRadius` is a comparison ceiling, not the exact optimal radius. -/

namespace DiskCovering.N27.Root

def upperRadiusQ : ℚ := 23079559 / 100000000

noncomputable def upperRadius : ℝ := (upperRadiusQ : ℝ)

theorem upperRadius_pos : 0 < upperRadius := by
  norm_num [upperRadius, upperRadiusQ]

theorem upperRadius_lt_quarter : upperRadius < 1 / 4 := by
  norm_num [upperRadius, upperRadiusQ]

theorem upperRadius_lt_one : upperRadius < 1 := by
  norm_num [upperRadius, upperRadiusQ]

theorem four_upperRadius_sq_lt : 4 * upperRadius ^ 2 < 107 / 500 := by
  norm_num [upperRadius, upperRadiusQ]

end DiskCovering.N27.Root
