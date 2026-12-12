module

public import DiskCovering.N30.Root.Isolation
public import DiskCovering.N30.Root.Radius
meta import DiskCovering.N30.Root.Isolation
meta import DiskCovering.N30.Root.Radius

@[expose] public section

namespace DiskCovering.N30.Root

def upperRadiusQ : ℚ := 218039432 / 10^9

def rootLowerQ : ℚ := 218039431341793678544840860664296882018541304099502617365505 / 10^60

def rootUpperQ : ℚ := 218039431341793678544840860664296882018541304099502617365506 / 10^60

noncomputable def upperRadius : ℝ := (upperRadiusQ : ℝ)

theorem root_bounds_strict : (rootLowerQ : ℝ) < radius ∧ radius < (rootUpperQ : ℝ) := by
  have hl : rootLowerQ < Root.Inputs.centerQ 15 - Root.Inputs.halfWidth := by native_decide
  have hu : Root.Inputs.centerQ 15 + Root.Inputs.halfWidth < rootUpperQ := by native_decide
  have h := abs_le.mp (Root.sharpened 15)
  change -(Root.Inputs.halfWidth : ℝ) ≤ radius - (Root.Inputs.centerQ 15 : ℝ) ∧
    radius - (Root.Inputs.centerQ 15 : ℝ) ≤ (Root.Inputs.halfWidth : ℝ) at h
  have hl' : (rootLowerQ : ℝ) < (Root.Inputs.centerQ 15 : ℝ) - (Root.Inputs.halfWidth : ℝ) := by exact_mod_cast hl
  have hu' : (Root.Inputs.centerQ 15 : ℝ) + (Root.Inputs.halfWidth : ℝ) < (rootUpperQ : ℝ) := by exact_mod_cast hu
  constructor <;> linarith only [h.1, h.2, hl', hu']

theorem radius_pos : 0 < radius := by
  have h : (0 : ℚ) < rootLowerQ := by decide +kernel
  exact (show (0 : ℝ) < (rootLowerQ : ℝ) by exact_mod_cast h).trans root_bounds_strict.1

theorem radius_lt_upperRadius : radius < upperRadius := by
  have h : rootUpperQ < upperRadiusQ := by decide +kernel
  exact root_bounds_strict.2.trans (Rat.cast_lt.mpr h)

end DiskCovering.N30.Root
