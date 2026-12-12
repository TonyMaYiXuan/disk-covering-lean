module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic

@[expose] public section

/-!
The wheel's single quartic envelope.  One seventh-order Taylor theorem is
combined with two explicit squared polynomial factorizations.  No theorem
about general Chebyshev polynomials is needed.

The independent rational reader verifies all coefficients
using exactly the error formula below.
-/

namespace DiskCovering.Energy.Analytic.TrigonometricQuartic

open Set
noncomputable section

def cosineSeventh (c z : ℝ) : ℝ :=
  Real.cos c*(1-z^2/2+z^4/24-z^6/720) -
    Real.sin c*(z-z^3/6+z^5/120-z^7/5040)

def cosine (c R z : ℝ) : ℝ :=
  Real.cos c*(1-R^6/23040+(-1/2+R^4/1280)*z^2+
    (1/24-R^2/480)*z^4) -
  Real.sin c*((1-R^4/384)*z+(-1/6+R^2/96)*z^3)

def error (c R : ℝ) : ℝ :=
  (|Real.cos c|)*R^6/23040 +
  (|Real.sin c|)*(R^5/1920+R^7/5040) + R^8/40320

def fifth (R z : ℝ) : ℝ := 16*z^5-20*R^2*z^3+5*R^4*z
def sixth (R z : ℝ) : ℝ := 32*z^6-48*R^2*z^4+18*R^4*z^2-R^6

theorem fifth_lower_factor (R z : ℝ) :
    R^5+fifth R z = (R+z)*(4*z^2-2*R*z-R^2)^2 := by
  unfold fifth
  ring

theorem fifth_upper_factor (R z : ℝ) :
    R^5-fifth R z = (R-z)*(4*z^2+2*R*z-R^2)^2 := by
  unfold fifth
  ring

theorem sixth_lower_factor (R z : ℝ) :
    R^6+sixth R z = 2*(4*z^3-3*R^2*z)^2 := by
  unfold sixth
  ring

theorem sixth_upper_factor (R z : ℝ) :
    R^6-sixth R z = 2*(R^2-z^2)*(4*z^2-R^2)^2 := by
  unfold sixth
  ring

theorem fifth_abs_le (R z : ℝ) (hz : |z| ≤ R) :
    |fifth R z| ≤ R^5 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  have hlo : 0 ≤ R^5+fifth R z := by
    rw [fifth_lower_factor]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hhi : 0 ≤ R^5-fifth R z := by
    rw [fifth_upper_factor]
    exact mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sixth_abs_le (R z : ℝ) (hz : |z| ≤ R) :
    |sixth R z| ≤ R^6 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  have hRz : 0 ≤ R^2-z^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ R+z by linarith)
    nlinarith
  have hlo : 0 ≤ R^6+sixth R z := by
    rw [sixth_lower_factor]
    positivity
  have hhi : 0 ≤ R^6-sixth R z := by
    rw [sixth_upper_factor]
    exact mul_nonneg (mul_nonneg (by norm_num) hRz) (sq_nonneg _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem taylor_cos_seven_eq (c x : ℝ) (hx : c ≠ x) :
    taylorWithinEval Real.cos 7 (uIcc c x) c x = cosineSeventh c (x-c) := by
  have hder (j : ℕ) : iteratedDerivWithin j Real.cos (uIcc c x) c =
      iteratedDeriv j Real.cos c :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
      Real.contDiff_cos.contDiffAt left_mem_uIcc
  rw [show 7 = 6+1 from rfl, taylorWithinEval_succ,
    show 6 = 5+1 from rfl, taylorWithinEval_succ,
    show 5 = 4+1 from rfl, taylorWithinEval_succ,
    show 4 = 3+1 from rfl, taylorWithinEval_succ,
    show 3 = 2+1 from rfl, taylorWithinEval_succ,
    show 2 = 1+1 from rfl, taylorWithinEval_succ,
    show 1 = 0+1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval]
  simp only [hder]
  norm_num [iteratedDeriv_succ, Real.deriv_cos, Real.deriv_sin,
    deriv_neg, cosineSeventh, Nat.factorial]
  ring

theorem seventh_error (c z : ℝ) :
    |Real.cos (c+z)-cosineSeventh c z| ≤ |z|^8/40320 := by
  by_cases hz : z = 0
  · simp [hz, cosineSeventh]
  have hne : c ≠ c+z := by intro h; apply hz; linarith
  obtain ⟨u,_,hu⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.cos) (n := 7) hne Real.contDiff_cos.contDiffOn
  rw [taylor_cos_seven_eq c (c+z) hne] at hu
  have hsub : c+z-c = z := by ring
  rw [hsub] at hu
  have hder8 : iteratedDeriv 8 Real.cos u = Real.cos u := by
    norm_num [iteratedDeriv_succ, Real.deriv_cos, Real.deriv_sin, deriv_neg]
  rw [hder8] at hu
  rw [hu, abs_div, abs_mul, abs_pow]
  norm_num [Nat.factorial]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one u)) (by norm_num)

theorem reduction_identity (c R z : ℝ) :
    cosineSeventh c z-cosine c R z =
      -(Real.cos c/23040)*sixth R z -
      (Real.sin c/1920)*fifth R z + (Real.sin c/5040)*z^7 := by
  unfold cosineSeventh cosine fifth sixth
  ring

private theorem reduction_error (c R z : ℝ) (hz : |z| ≤ R) :
    |cosineSeventh c z-cosine c R z| ≤
      (|Real.cos c|)*R^6/23040 +
      (|Real.sin c|)*R^5/1920 + (|Real.sin c|)*R^7/5040 := by
  have h6 : |-(Real.cos c/23040)*sixth R z| ≤ (|Real.cos c|)*R^6/23040 := by
    calc
      _ = (|Real.cos c|/23040)*|sixth R z| := by
        rw [abs_mul, abs_neg, abs_div]
        norm_num
      _ ≤ (|Real.cos c|/23040)*R^6 :=
        mul_le_mul_of_nonneg_left (sixth_abs_le R z hz) (by positivity)
      _ = _ := by ring
  have h5 : |-(Real.sin c/1920)*fifth R z| ≤ (|Real.sin c|)*R^5/1920 := by
    calc
      _ = (|Real.sin c|/1920)*|fifth R z| := by
        rw [abs_mul, abs_neg, abs_div]
        norm_num
      _ ≤ (|Real.sin c|/1920)*R^5 :=
        mul_le_mul_of_nonneg_left (fifth_abs_le R z hz) (by positivity)
      _ = _ := by ring
  have h7 : |(Real.sin c/5040)*z^7| ≤ (|Real.sin c|)*R^7/5040 := by
    calc
      _ = (|Real.sin c|/5040)*|z|^7 := by
        rw [abs_mul, abs_div, abs_pow]
        norm_num
      _ ≤ (|Real.sin c|/5040)*R^7 := by gcongr
      _ = _ := by ring
  rw [reduction_identity]
  have he : -(Real.cos c/23040)*sixth R z - (Real.sin c/1920)*fifth R z =
      -(Real.cos c/23040)*sixth R z + -(Real.sin c/1920)*fifth R z := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h6 h5)) h7)

theorem cosine_error (c R z : ℝ) (hz : |z| ≤ R) :
    |Real.cos (c+z)-cosine c R z| ≤ error c R := by
  have ht : |Real.cos (c+z)-cosineSeventh c z| ≤ R^8/40320 := by
    refine (seventh_error c z).trans ?_
    gcongr
  have hr := reduction_error c R z hz
  have htriangle := abs_sub_le (Real.cos (c+z)) (cosineSeventh c z) (cosine c R z)
  unfold error
  linarith

theorem weighted_cosine_error (a c R z : ℝ) (hz : |z| ≤ R) :
    |a*Real.cos (c+z)-a*cosine c R z| ≤ (|a|)*error c R := by
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (cosine_error c R z hz) (abs_nonneg _)


end
end DiskCovering.Energy.Analytic.TrigonometricQuartic
