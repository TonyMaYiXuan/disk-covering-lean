module

public import DiskCovering.Energy.Analytic.TrigonometricCubic
public import DiskCovering.Energy.Analytic.CubicEnvelope

@[expose] public section

/-! A first-degree cosine envelope on a complete closed interval.

The even part uses the midpoint of its range.  The odd part absorbs the
third-degree Chebyshev term into its linear coefficient.  No subdivision
or sampling of the phase interval is used. -/

namespace DiskCovering.Energy.Analytic.AffineCosineEnvelope
open scoped BigOperators
open Set
noncomputable section

def value (c R z : ℝ) : ℝ :=
  Real.cos c * ((1 + Real.cos R) / 2) -
    Real.sin c * (1 - R^2 / 8) * z

def error (c R : ℝ) : ℝ :=
  |Real.cos c| * ((1 - Real.cos R) / 2) +
    |Real.sin c| * (R^3 / 24 + R^5 / 120)

theorem chebyshev_cubic {R z : ℝ} (hz : |z| ≤ R) :
    |z^3 - 3 * R^2 * z / 4| ≤ R^3 / 4 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hz
  have hp := mul_nonneg (sub_nonneg.mpr hhi) (sq_nonneg (2*z+R))
  have hn := mul_nonneg (by linarith : 0 ≤ R+z) (sq_nonneg (2*z-R))
  apply abs_le.mpr
  constructor <;> nlinarith only [hp, hn]

private theorem taylor_sin_zero (z : ℝ) (hz : (0 : ℝ) ≠ z) :
    taylorWithinEval Real.sin 4 (uIcc 0 z) 0 z = z - z^3/6 := by
  have hder (j : ℕ) : iteratedDerivWithin j Real.sin (uIcc 0 z) 0 =
      iteratedDeriv j Real.sin 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hz)
      Real.contDiff_sin.contDiffAt left_mem_uIcc
  rw [taylorWithinEval_succ (n := 3), taylorWithinEval_succ (n := 2),
    taylorWithinEval_succ (n := 1), taylorWithinEval_succ (n := 0),
    taylor_within_zero_eval]
  simp only [hder]
  norm_num [iteratedDeriv_succ, Real.deriv_cos, Real.deriv_sin,
    deriv_neg, Nat.factorial];
  ring

theorem sin_cubic_error (z : ℝ) :
    |Real.sin z - (z-z^3/6)| ≤ |z|^5/120 := by
  by_cases hz : z = 0
  · simp [hz]
  have hne : (0 : ℝ) ≠ z := Ne.symm hz
  obtain ⟨u, _, hu⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.sin) (n := 4) hne Real.contDiff_sin.contDiffOn
  rw [taylor_sin_zero z hne] at hu
  rw [hu, abs_div, abs_mul, abs_pow]
  norm_num [Nat.factorial, iteratedDeriv_succ, Real.deriv_cos,
    Real.deriv_sin, deriv_neg]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one u))
    (by norm_num)

theorem sin_affine_error {R z : ℝ} (hz : |z| ≤ R) :
    |Real.sin z - (1-R^2/8)*z| ≤ R^3/24+R^5/120 := by
  have hR : 0 ≤ R := (abs_nonneg z).trans hz
  have hid : Real.sin z - (1-R^2/8)*z =
      (Real.sin z - (z-z^3/6)) - (z^3-3*R^2*z/4)/6 := by ring
  rw [hid]
  calc
    _ ≤ |Real.sin z-(z-z^3/6)| + |(z^3-3*R^2*z/4)/6| := by
      convert! abs_add_le (Real.sin z-(z-z^3/6)) (-((z^3-3*R^2*z/4)/6)) using 1;
        simp [sub_eq_add_neg]
    _ ≤ |z|^5/120 + (R^3/4)/6 := by
      apply add_le_add (sin_cubic_error z)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      exact div_le_div_of_nonneg_right (chebyshev_cubic hz) (by norm_num)
    _ ≤ R^5/120 + (R^3/4)/6 := by gcongr
    _ = _ := by ring

theorem cos_midpoint_error {R z : ℝ}
    (hR : R ≤ Real.pi) (hz : |z| ≤ R) :
    |Real.cos z - (1+Real.cos R)/2| ≤ (1-Real.cos R)/2 := by
  have hlo : Real.cos R ≤ Real.cos z := by
    rw [← Real.cos_abs z]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z) hR hz
  have hhi := Real.cos_le_one z
  apply abs_le.mpr
  constructor <;> linarith

/-- The full interval includes both endpoints and the zero-radius case. -/
theorem bound {c R z : ℝ} (hR : R ≤ Real.pi) (hz : |z| ≤ R) :
    |Real.cos (c+z) - value c R z| ≤ error c R := by
  have hid : Real.cos (c+z) - value c R z =
      Real.cos c * (Real.cos z-(1+Real.cos R)/2) -
      Real.sin c * (Real.sin z-(1-R^2/8)*z) := by
    rw [Real.cos_add]
    dsimp [value]
    ring
  rw [hid]
  calc
    _ ≤ |Real.cos c * (Real.cos z-(1+Real.cos R)/2)| +
        |Real.sin c * (Real.sin z-(1-R^2/8)*z)| := by
      convert! abs_add_le (Real.cos c * (Real.cos z-(1+Real.cos R)/2))
          (-(Real.sin c * (Real.sin z-(1-R^2/8)*z))) using 1;
        simp [sub_eq_add_neg]
    _ ≤ error c R := by
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (cos_midpoint_error hR hz) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (sin_affine_error hz) (abs_nonneg _))

theorem average {I : Type*} [Fintype I]
    (x z : I → ℝ) (hsum : ∑ i, x i = 1) (c R : ℝ) :
    value c R (∑ i, x i*z i) = ∑ i, x i * value c R (z i) := by
  simp only [value, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hsum, one_mul]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Per-vertex lower bounds imply the same lower bound on every convex
combination. Coefficients may have either sign. -/
theorem lower_of_vertex_bounds {I : Type*} [Fintype I]
    (x z L : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    {c R a : ℝ} (hR : R ≤ Real.pi) (hz : ∀ i, |z i| ≤ R)
    (hL : ∀ i, L i ≤ -a*value c R (z i)-|a| *error c R) :
    (∑ i, x i*L i) ≤ -a*Real.cos (c+∑ i, x i*z i) := by
  have havg : |∑ i, x i*z i| ≤ R :=
    DiskCovering.Energy.Analytic.CubicSimplex.phase_abs_le x z hx hsum R hz
  have hb := bound (c := c) hR havg
  have hmul : |a*(Real.cos (c+∑ i, x i*z i)-
      value c R (∑ i, x i*z i))| ≤ |a| *error c R := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have hu := (abs_le.mp hmul).2
  have hl : (∑ i, x i*L i) ≤
      -a*value c R (∑ i, x i*z i)-|a| *error c R := by
    calc
      _ ≤ ∑ i, x i*(-a*value c R (z i)-|a| *error c R) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hL i) (hx i))
      _ = _ := by
        rw [average x z hsum]
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [hsum, one_mul, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
  nlinarith only [hl, hu]

end
end DiskCovering.Energy.Analytic.AffineCosineEnvelope
