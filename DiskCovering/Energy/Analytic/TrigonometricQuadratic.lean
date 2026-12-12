module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic

@[expose] public section

/-!
Fourth-order analytic layer: fourth Taylor polynomial reduced
to a quadratic by two explicit polynomial bounds, and an affine envelope.

There are no assumed whole-domain envelope fields or admitted theorems.
The Lagrange remainder proof follows the supplied TrigonometricCubic.lean.
-/

namespace DiskCovering.Energy.Analytic.TrigonometricQuadratic

open scoped BigOperators
open Set
noncomputable section

def cosineFourth (c z : ℝ) : ℝ :=
  Real.cos c * (1 - z^2/2 + z^4/24) - Real.sin c * (z - z^3/6)

def cosine (c R z : ℝ) : ℝ :=
  Real.cos c * (1 - R^4/192 + (-1/2 + R^2/24)*z^2) -
    Real.sin c * (1 - R^2/8)*z

def error (c R : ℝ) : ℝ :=
  |Real.sin c| * R^3/24 + |Real.cos c| * R^4/192 + R^5/120

def affine (c z : ℝ) : ℝ := Real.cos c - Real.sin c*z

private theorem taylor_cos_four_eq (c x : ℝ) (hx : c ≠ x) :
    taylorWithinEval Real.cos 4 (uIcc c x) c x = cosineFourth c (x-c) := by
  have hder (j : ℕ) : iteratedDerivWithin j Real.cos (uIcc c x) c =
      iteratedDeriv j Real.cos c :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
      Real.contDiff_cos.contDiffAt left_mem_uIcc
  rw [show 4 = 3+1 from rfl, taylorWithinEval_succ,
    show 3 = 2+1 from rfl, taylorWithinEval_succ,
    show 2 = 1+1 from rfl, taylorWithinEval_succ,
    show 1 = 0+1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval]
  simp only [hder]
  norm_num [iteratedDeriv_succ, Real.deriv_cos, Real.deriv_sin,
    deriv_neg, cosineFourth, Nat.factorial]
  ring

theorem cosine_fourth_error (c z : ℝ) :
    |Real.cos (c+z) - cosineFourth c z| ≤ |z|^5/120 := by
  by_cases hz : z = 0
  · simp [hz, cosineFourth]
  have hne : c ≠ c+z := by intro h; apply hz; linarith
  obtain ⟨u, _, hu⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.cos) (n := 4) hne Real.contDiff_cos.contDiffOn
  rw [taylor_cos_four_eq c (c+z) hne] at hu
  have hsub : c+z-c = z := by ring
  rw [hsub] at hu
  have hder5 : iteratedDeriv 5 Real.cos u = -Real.sin u := by
    norm_num [iteratedDeriv_succ, Real.deriv_cos, Real.deriv_sin, deriv_neg]
  rw [hder5] at hu
  rw [hu, abs_div, abs_mul, abs_pow, abs_neg]
  norm_num [Nat.factorial]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one u)) (by norm_num)

private theorem taylor_cos_one_eq (c x : ℝ) (hx : c ≠ x) :
    taylorWithinEval Real.cos 1 (uIcc c x) c x = affine c (x-c) := by
  have hder (j : ℕ) : iteratedDerivWithin j Real.cos (uIcc c x) c =
      iteratedDeriv j Real.cos c :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
      Real.contDiff_cos.contDiffAt left_mem_uIcc
  rw [show 1 = 0+1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval]
  simp only [hder]
  norm_num [iteratedDeriv_succ, Real.deriv_cos, affine, Nat.factorial]
  ring

theorem affine_error (c z : ℝ) :
    |Real.cos (c+z) - affine c z| ≤ |z|^2/2 := by
  by_cases hz : z = 0
  · simp [hz, affine]
  have hne : c ≠ c+z := by intro h; apply hz; linarith
  obtain ⟨u, _, hu⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.cos) (n := 1) hne Real.contDiff_cos.contDiffOn
  rw [taylor_cos_one_eq c (c+z) hne] at hu
  have hsub : c+z-c = z := by ring
  rw [hsub] at hu
  have hder2 : iteratedDeriv 2 Real.cos u = -Real.cos u := by
    norm_num [iteratedDeriv_succ, Real.deriv_cos, Real.deriv_sin]
  rw [hder2] at hu
  rw [hu, abs_div, abs_mul, abs_pow, abs_neg]
  norm_num [Nat.factorial]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one u)) (by norm_num)

/-- This is the only degree-three extremal-polynomial fact needed. -/
theorem cubic_reduction (R z : ℝ) (hz : |z| ≤ R) :
    |z^3 - (3/4 : ℝ)*R^2*z| ≤ R^3/4 := by
  rcases abs_le.mp hz with ⟨hl, hu⟩
  have hm := mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (2*z+R))
  have hp := mul_nonneg (show 0 ≤ R+z by linarith) (sq_nonneg (2*z-R))
  apply abs_le.mpr
  constructor <;> nlinarith

/-- This is the only degree-four extremal-polynomial fact needed. -/
theorem quartic_reduction (R z : ℝ) (hz : |z| ≤ R) :
    |z^4 - R^2*z^2 + R^4/8| ≤ R^4/8 := by
  rcases abs_le.mp hz with ⟨hl, hu⟩
  have hs : 0 ≤ R^2-z^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ R+z by linarith)]
  have hm := mul_nonneg (show 0 ≤ (8:ℝ)*z^2 by positivity) hs
  have hp := sq_nonneg (2*z^2-R^2)
  apply abs_le.mpr
  constructor <;> nlinarith

private theorem reduction_error (c R z : ℝ) (hz : |z| ≤ R) :
    |cosineFourth c z - cosine c R z| ≤
      |Real.sin c| * R^3/24 + |Real.cos c| * R^4/192 := by
  have hid : cosineFourth c z - cosine c R z =
      (Real.sin c/6)*(z^3-(3/4:ℝ)*R^2*z) +
      (Real.cos c/24)*(z^4-R^2*z^2+R^4/8) := by
    unfold cosineFourth cosine
    ring
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · calc
      |(Real.sin c/6)*(z^3-(3/4:ℝ)*R^2*z)| =
          (|Real.sin c|/6)*|z^3-(3/4:ℝ)*R^2*z| := by
            rw [abs_mul, abs_div]
            norm_num
      _ ≤ (|Real.sin c|/6)*(R^3/4) :=
        mul_le_mul_of_nonneg_left (cubic_reduction R z hz) (by positivity)
      _ = _ := by ring
  · calc
      |(Real.cos c/24)*(z^4-R^2*z^2+R^4/8)| =
          (|Real.cos c|/24)*|z^4-R^2*z^2+R^4/8| := by
            rw [abs_mul, abs_div]
            norm_num
      _ ≤ (|Real.cos c|/24)*(R^4/8) :=
        mul_le_mul_of_nonneg_left (quartic_reduction R z hz) (by positivity)
      _ = _ := by ring

/-- A proved uniform quadratic envelope; callers supply only a radius bound. -/
theorem cosine_error (c R z : ℝ) (hz : |z| ≤ R) :
    |Real.cos (c+z)-cosine c R z| ≤ error c R := by
  have ht : |Real.cos (c+z)-cosineFourth c z| ≤ R^5/120 := by
    refine (cosine_fourth_error c z).trans ?_
    gcongr
  have hr := reduction_error c R z hz
  have htriangle := abs_sub_le (Real.cos (c+z)) (cosineFourth c z) (cosine c R z)
  unfold error
  linarith

theorem weighted_cosine_error (a c R z : ℝ) (hz : |z| ≤ R) :
    |a*Real.cos (c+z)-a*cosine c R z| ≤ |a| * error c R := by
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (cosine_error c R z hz) (abs_nonneg _)

theorem weighted_affine_error (a c R z : ℝ) (hz : |z| ≤ R) :
    |a*Real.cos (c+z)-a*affine c z| ≤ |a| * R^2/2 := by
  rw [← mul_sub, abs_mul]
  calc
    _ ≤ |a| * (|z|^2/2) :=
      mul_le_mul_of_nonneg_left (affine_error c z) (abs_nonneg _)
    _ ≤ |a| * (R^2/2) := by gcongr
    _ = _ := by ring


end
end DiskCovering.Energy.Analytic.TrigonometricQuadratic
