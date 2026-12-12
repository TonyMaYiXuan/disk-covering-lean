module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic

@[expose] public section

/-! Cubic cosine approximation, including the fourth-order remainder.
This is the analytic meaning of the cubic tables used by the candidate
Bernstein checker. The centre and displacement are real; rational rounding
is a separate, finite error budget. -/

namespace DiskCovering.Energy.Analytic.TrigonometricCubic
open scoped BigOperators
open Set
noncomputable section

def cosine (c y : ℝ) : ℝ :=
  Real.cos c * (1 - y^2 / 2) - Real.sin c * (y - y^3 / 6)

private theorem taylor_cos_eq (c x : ℝ) (hx : c ≠ x) :
    taylorWithinEval Real.cos 3 (uIcc c x) c x = cosine c (x - c) := by
  have hder (j : ℕ) : iteratedDerivWithin j Real.cos (uIcc c x) c =
      iteratedDeriv j Real.cos c :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
      Real.contDiff_cos.contDiffAt (left_mem_uIcc)
  rw [show 3 = 2 + 1 from rfl, taylorWithinEval_succ,
    show 2 = 1 + 1 from rfl, taylorWithinEval_succ,
    show 1 = 0 + 1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval]
  simp only [hder]
  norm_num [iteratedDeriv_succ, Real.deriv_cos, Real.deriv_sin,
    deriv_neg, cosine, Nat.factorial]
  ring

/-- The bound is `|y|⁴/24`, not the weaker mean-value remainder `/6`. -/
theorem cosine_error (c y : ℝ) :
    |Real.cos (c + y) - cosine c y| ≤ |y|^4 / 24 := by
  by_cases hy : y = 0
  · simp [hy, cosine]
  have hne : c ≠ c + y := by intro h; apply hy; linarith
  obtain ⟨z, _, hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.cos) (n := 3) hne Real.contDiff_cos.contDiffOn
  rw [taylor_cos_eq c (c + y) hne] at hz
  have hsub : c + y - c = y := by ring
  rw [hsub] at hz
  rw [hz, abs_div, abs_mul, abs_pow]
  norm_num [Nat.factorial]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one z))
    (by norm_num)

theorem weighted_cosine_error (a c y R : ℝ) (hR : |y| ≤ R) :
    |a * Real.cos (c + y) - a * cosine c y| ≤ |a| * R^4 / 24 := by
  rw [← mul_sub, abs_mul]
  calc
    |a| * |Real.cos (c + y) - cosine c y| ≤ |a| * (|y|^4 / 24) :=
      mul_le_mul_of_nonneg_left (cosine_error c y) (abs_nonneg _)
    _ ≤ |a| * (R^4 / 24) := by gcongr
    _ = _ := by ring

/-- Two independently rounded cosine/sine multipliers consume the sum of
their errors, scaled by the cubic even/odd factors. -/
theorem rounded_cosine_error (a c y u v eu ev : ℝ)
    (hu : |u - a * Real.cos c| ≤ eu)
    (hv : |v + a * Real.sin c| ≤ ev) :
    |(u * (1 - y^2/2) + v * (y - y^3/6)) - a * cosine c y| ≤
      eu * |1 - y^2/2| + ev * |y - y^3/6| := by
  have hid : (u * (1 - y^2/2) + v * (y - y^3/6)) - a * cosine c y =
      (u - a * Real.cos c) * (1 - y^2/2) +
      (v + a * Real.sin c) * (y - y^3/6) := by dsimp [cosine]; ring
  rw [hid]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hv (abs_nonneg _)))

end
end DiskCovering.Energy.Analytic.TrigonometricCubic
