module

public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Tactic
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

/-! The exact thresholds in the offline certificate generator.
These constants bound the root and the geometric reductions; none defines the
candidate radius.
-/

namespace DiskCovering.N18.Root

def thresholdU : ℚ := 14508385882029 / 50000000000000
def arcCapA : ℚ := 2343 / 25000
def fourRodCap : ℚ := 4927 / 25000
def sixRodCap : ℚ := 33621 / 100000

theorem thresholdU_pos : (0 : ℝ) < (thresholdU : ℝ) := by
  norm_num [thresholdU]

theorem thresholdU_lt_third : (thresholdU : ℝ) < 1 / 3 := by
  norm_num [thresholdU]

theorem thresholdU_lt_half : (thresholdU : ℝ) < 1 / 2 := by
  norm_num [thresholdU]

theorem origin_capacity_radius_domain :
    (1 / 4 : ℝ) < (thresholdU : ℝ) ∧
      0 < 1 - 4 * (thresholdU : ℝ) + 2 * (thresholdU : ℝ) ^ 2 := by
  norm_num [thresholdU]

theorem arcCapA_pos : (0 : ℝ) < (arcCapA : ℝ) := by
  norm_num [arcCapA]

theorem arcCapA_lt_sixth : (arcCapA : ℝ) < 1 / 6 := by
  norm_num [arcCapA]

theorem geometric_budget_constants :
    (fourRodCap : ℝ) + 8 * (arcCapA : ℝ) < 1 ∧
    2 * (fourRodCap : ℝ) < 1 ∧
    (fourRodCap : ℝ) < 1 / 3 ∧
    (sixRodCap : ℝ) + 7 * (arcCapA : ℝ) < 1 ∧
    (sixRodCap : ℝ) < 1 / 2 ∧
    2 * (arcCapA : ℝ) < 1 / 2 := by
  norm_num [arcCapA, fourRodCap, sixRodCap]

/-- The decimal bounds are deliberately much wider than the Taylor remainder.
They are rational witnesses, with the existing generic trigonometric soundness
theorem as their sole continuous interpretation. -/
def angleThresholdCheck : Bool :=
  (Exact.Interval.RationalTrig.checkSinTurn (arcCapA / 2) (29018 / 100000) (29020 / 100000) &&
  Exact.Interval.RationalTrig.checkSinTurn (fourRodCap / 2) (580338 / 1000000) (580340 / 1000000)) &&
  Exact.Interval.RationalTrig.checkSinTurn (sixRodCap / 2) (870507 / 1000000) (870510 / 1000000)

theorem angleThresholdCheck_true : angleThresholdCheck = true := by
  native_decide

private theorem sin_pi_rat_lower (a lo hi : ℚ)
    (h : Exact.Interval.RationalTrig.checkSinTurn (a / 2) lo hi = true) :
    (lo : ℝ) ≤ Real.sin (Real.pi * (a : ℝ)) := by
  have hs := (Exact.Interval.RationalTrig.sinTurnBounds_sound (a / 2) lo hi h).1
  have heq : 2 * Real.pi * ((a / 2 : ℚ) : ℝ) = Real.pi * (a : ℝ) := by
    push_cast
    ring
  rwa [heq] at hs

theorem sine_arcCapA_gt :
    (thresholdU : ℝ) < Real.sin (Real.pi * (arcCapA : ℝ)) := by
  have checks := angleThresholdCheck_true
  simp only [angleThresholdCheck, Bool.and_eq_true] at checks
  have hs := sin_pi_rat_lower arcCapA (29018 / 100000) (29020 / 100000) checks.1.1
  have hlo : (thresholdU : ℝ) < ((29018 / 100000 : ℚ) : ℝ) := by
    norm_num [thresholdU]
  exact hlo.trans_le hs

theorem sine_fourRodCap_gt :
    2 * (thresholdU : ℝ) < Real.sin (Real.pi * (fourRodCap : ℝ)) := by
  have checks := angleThresholdCheck_true
  simp only [angleThresholdCheck, Bool.and_eq_true] at checks
  have hs := sin_pi_rat_lower fourRodCap (580338 / 1000000) (580340 / 1000000) checks.1.2
  have hlo : 2 * (thresholdU : ℝ) < ((580338 / 1000000 : ℚ) : ℝ) := by
    norm_num [thresholdU]
  exact hlo.trans_le hs

theorem sine_sixRodCap_gt :
    3 * (thresholdU : ℝ) < Real.sin (Real.pi * (sixRodCap : ℝ)) := by
  have checks := angleThresholdCheck_true
  simp only [angleThresholdCheck, Bool.and_eq_true] at checks
  have hs := sin_pi_rat_lower sixRodCap (870507 / 1000000) (870510 / 1000000) checks.2
  have hlo : 3 * (thresholdU : ℝ) < ((870507 / 1000000 : ℚ) : ℝ) := by
    norm_num [thresholdU]
  exact hlo.trans_le hs

end DiskCovering.N18.Root
