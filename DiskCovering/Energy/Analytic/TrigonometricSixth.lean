module

public import DiskCovering.Energy.Simplex.QuarticSimplex
public import DiskCovering.Energy.Analytic.CosinePolynomial

@[expose] public section

/-! A sixth-order cosine Taylor enclosure and its complete ordered
polarization. The polynomial is degree six even when the underlying
geometric objective is quartic in unit-circle coordinates. -/

namespace DiskCovering.Energy.Analytic.TrigonometricSixth

open Set
open scoped BigOperators
noncomputable section

def cosine (c z : ℝ) : ℝ :=
  Real.cos c*(1-z^2/2+z^4/24-z^6/720) -
    Real.sin c*(z-z^3/6+z^5/120)

private theorem taylor_cos_six_eq (c x : ℝ) (hx : c ≠ x) :
    taylorWithinEval Real.cos 6 (uIcc c x) c x = cosine c (x-c) := by
  have hder (j : ℕ) : iteratedDerivWithin j Real.cos (uIcc c x) c =
      iteratedDeriv j Real.cos c :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
      Real.contDiff_cos.contDiffAt left_mem_uIcc
  rw [show 6 = 5+1 from rfl, taylorWithinEval_succ,
    show 5 = 4+1 from rfl, taylorWithinEval_succ,
    show 4 = 3+1 from rfl, taylorWithinEval_succ,
    show 3 = 2+1 from rfl, taylorWithinEval_succ,
    show 2 = 1+1 from rfl, taylorWithinEval_succ,
    show 1 = 0+1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval]
  simp only [hder]
  norm_num [iteratedDeriv_succ, Real.deriv_cos, Real.deriv_sin,
    deriv_neg, cosine, Nat.factorial]
  ring

theorem error (c z : ℝ) :
    |Real.cos (c+z)-cosine c z| ≤ |z|^7/5040 := by
  by_cases hz : z = 0
  · simp [hz, cosine]
  have hne : c ≠ c+z := by intro h; apply hz; linarith
  obtain ⟨u,_,hu⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.cos) (n := 6) hne Real.contDiff_cos.contDiffOn
  rw [taylor_cos_six_eq c (c+z) hne] at hu
  have hsub : c+z-c = z := by ring
  rw [hsub] at hu
  have hder7 : iteratedDeriv 7 Real.cos u = Real.sin u := by
    norm_num [iteratedDeriv_succ, Real.deriv_cos, Real.deriv_sin, deriv_neg]
  rw [hder7] at hu
  rw [hu, abs_div, abs_mul, abs_pow]
  norm_num [Nat.factorial]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one u)) (by norm_num)

theorem error_on_interval (c R z : ℝ) (hz : |z| ≤ R) :
    |Real.cos (c+z)-cosine c z| ≤ R^7/5040 := by
  refine (error c z).trans ?_
  gcongr

def coefficients (c : ℝ) : Fin 7 → ℝ := ![
  Real.cos c, -Real.sin c, -Real.cos c/2, Real.sin c/6,
  Real.cos c/24, -Real.sin c/120, -Real.cos c/720]

variable {I : Type*} [Fintype I]

def polar (z : I → ℝ) (c : ℝ) (t : Fin 6 → I) : ℝ :=
  Simplex.QuarticSimplex.polar z (coefficients c) t

theorem representation (x z : I → ℝ) (hx : ∑ i, x i = 1) (c : ℝ) :
    Simplex.QuarticSimplex.average x (polar z c) = cosine c (∑ i, x i*z i) := by
  unfold polar
  rw [Simplex.QuarticSimplex.polar_representation x z hx]
  simp [Fin.sum_univ_succ, coefficients, cosine]
  ring

/-- The full six-index ordered polarization represents the lower Taylor
coefficient. The statement quantifies every tuple, not only stored orbit
representatives; consumers must prove that their finite gate covers them. -/
theorem weighted_lower (x z : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 1) (a c R : ℝ) (hz : ∀ i, |z i| ≤ R) :
    Simplex.QuarticSimplex.average x
      (fun t : Fin 6 → I => -a*polar z c t - |a| * R^7/5040) ≤
        -a*Real.cos (c+∑ i, x i*z i) := by
  have he := error_on_interval c R (∑ i, x i*z i)
    (Simplex.QuarticSimplex.phase_abs_le x z hx hsum R hz)
  have ha : |a*(Real.cos (c+∑ i, x i*z i)-cosine c (∑ i, x i*z i))| ≤
      |a| * R^7/5040 := by
    rw [abs_mul]
    calc
      _ ≤ |a| * (R^7/5040) := mul_le_mul_of_nonneg_left he (abs_nonneg _)
      _ = _ := by ring
  have h := (abs_le.mp ha).2
  rw [Simplex.QuarticSimplex.average_sub, Simplex.QuarticSimplex.average_smul,
    representation x z hsum, Simplex.QuarticSimplex.average_const x hsum]
  linarith

variable {M J : Type*} [Fintype M] [Fintype J]

/-- Combine the scalar Taylor inequalities with a finite quadratic-form
lower bound. The vector h is arbitrary and all phase coordinates are shared. -/
theorem second_lower (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 1) (a c R : M → ℝ) (z : M → I → ℝ)
    (frequency : M → J → ℝ) (h : J → ℝ) (γ : ℝ)
    (hz : ∀ m i, |z m i| ≤ R m)
    (hcoeff : ∀ t : Fin 6 → I,
      γ*(∑ j, h j^2) ≤
        ∑ m, (-a m*polar (z m) (c m) t - |a m| * (R m)^7/5040) *
          (DiskCovering.Energy.Analytic.CosinePolynomial.phase (frequency m) h)^2) :
    γ*(∑ j, h j^2) ≤
      ∑ m, -a m*Real.cos (c m+∑ i, x i*z m i) *
        (DiskCovering.Energy.Analytic.CosinePolynomial.phase (frequency m) h)^2 := by
  have hp := Simplex.QuarticSimplex.average_mono x hx
    (fun _ : Fin 6 → I => γ*(∑ j, h j^2))
    (fun t => ∑ m,
      (-a m*polar (z m) (c m) t - |a m| * (R m)^7/5040) *
        (DiskCovering.Energy.Analytic.CosinePolynomial.phase (frequency m) h)^2) hcoeff
  rw [Simplex.QuarticSimplex.average_const x hsum, Simplex.QuarticSimplex.average_sum] at hp
  have hb (m : M) :
      Simplex.QuarticSimplex.average x (fun t : Fin 6 → I =>
        (-a m*polar (z m) (c m) t - |a m| * (R m)^7/5040) *
          (DiskCovering.Energy.Analytic.CosinePolynomial.phase (frequency m) h)^2) ≤
      -a m*Real.cos (c m+∑ i, x i*z m i)*
        (DiskCovering.Energy.Analytic.CosinePolynomial.phase (frequency m) h)^2 := by
    have hmul := mul_le_mul_of_nonneg_right
      (weighted_lower x (z m) hx hsum (a m) (c m) (R m) (hz m))
      (sq_nonneg (DiskCovering.Energy.Analytic.CosinePolynomial.phase (frequency m) h))
    simpa [Simplex.QuarticSimplex.average, Finset.sum_mul, mul_assoc] using hmul
  exact hp.trans (Finset.sum_le_sum (fun m _ => hb m))

end
end DiskCovering.Energy.Analytic.TrigonometricSixth
