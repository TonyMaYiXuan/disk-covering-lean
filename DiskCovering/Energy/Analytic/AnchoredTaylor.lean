module

public import DiskCovering.Energy.Analytic.TrigonometricCubic
public import DiskCovering.Energy.Analytic.TrigonometricQuadratic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic

@[expose] public section

/-!
The division-free, one-sided Taylor support used by the actual 93-rod
candidate certificate. In particular the two endpoints `lo` and `hi` are
kept separate. There is no puncture at zero and no appeal to a numerical
stationarity residual or to convexity of the full angle domain.

The sine estimate follows from the cubic Taylor remainder and the global
sine Lipschitz bound. The auxiliary quotient h(t) need not be introduced
or differentiated. The estimates below even hold without T < 1.


-/

namespace DiskCovering.Energy.Analytic.AnchoredTaylor

open Set
open scoped BigOperators
noncomputable section

private theorem taylor_sin_two_eq (x : ℝ) (hx : (0 : ℝ) ≠ x) :
    taylorWithinEval Real.sin 2 (uIcc 0 x) 0 x = x := by
  have hder (j : ℕ) : iteratedDerivWithin j Real.sin (uIcc 0 x) 0 =
      iteratedDeriv j Real.sin 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
      Real.contDiff_sin.contDiffAt left_mem_uIcc
  rw [show 2 = 1 + 1 from rfl, taylorWithinEval_succ,
    show 1 = 0 + 1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval]
  simp only [hder]
  norm_num [iteratedDeriv_succ, Real.deriv_sin, Real.deriv_cos,
    deriv_neg, Nat.factorial]

theorem sine_linear_error (t : ℝ) :
    |Real.sin t - t| ≤ |t| ^ 3 / 6 := by
  by_cases ht : t = 0
  · simp [ht]
  have hne : (0 : ℝ) ≠ t := Ne.symm ht
  obtain ⟨z, _, hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.sin) (n := 2) hne Real.contDiff_sin.contDiffOn
  rw [taylor_sin_two_eq t hne] at hz
  have hd : iteratedDeriv 3 Real.sin z = -Real.cos z := by
    norm_num [iteratedDeriv_succ, Real.deriv_sin, Real.deriv_cos, deriv_neg]
  rw [hd, sub_zero] at hz
  rw [hz, abs_div, abs_mul, abs_pow, abs_neg]
  norm_num [Nat.factorial]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one z)) (by norm_num)

/-- This is the source's two one-sided bounds after multiplying by t².
It remains exact at t=0. -/
theorem sine_remainder_bounds {lo hi t : ℝ}
    (hlo : lo ≤ t) (hhi : t ≤ hi) (hlo0 : lo ≤ 0) (hhi0 : 0 ≤ hi) :
    -(hi / 3) * t ^ 2 ≤ 2 * (Real.sin t - t) ∧
      2 * (Real.sin t - t) ≤ -(lo / 3) * t ^ 2 := by
  have he := sine_linear_error t
  have hs := Real.abs_sin_sub_sin_le t 0
  simp only [Real.sin_zero, sub_zero] at hs
  have hlowProd := mul_le_mul_of_nonneg_right hlo (sq_nonneg t)
  have hhighProd := mul_le_mul_of_nonneg_right hhi (sq_nonneg t)
  have hzeroLow := mul_nonpos_of_nonpos_of_nonneg hlo0 (sq_nonneg t)
  have hzeroHigh := mul_nonneg hhi0 (sq_nonneg t)
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht] at he hs
    obtain ⟨heLo, heHi⟩ := abs_le.mp he
    have hsin := (abs_le.mp hs).2
    constructor <;> nlinarith
  · have ht' : t ≤ 0 := (lt_of_not_ge ht).le
    rw [abs_of_nonpos ht'] at he hs
    obtain ⟨heLo, heHi⟩ := abs_le.mp he
    have hsin := (abs_le.mp hs).1
    constructor <;> nlinarith

/-- Multiplication by t² removes both removable quotients from the cosine
estimate. Only the supplied absolute displacement bound is used. -/
theorem cosine_remainder_bounds {T t : ℝ} (hT : |t| ≤ T) :
    (1 - T ^ 2 / 12) * t ^ 2 ≤ 2 * (1 - Real.cos t) ∧
      2 * (1 - Real.cos t) ≤ t ^ 2 := by
  have h4 := DiskCovering.Energy.Analytic.TrigonometricCubic.cosine_error 0 t
  have h2 := DiskCovering.Energy.Analytic.TrigonometricQuadratic.affine_error 0 t
  simp only [zero_add, DiskCovering.Energy.Analytic.TrigonometricCubic.cosine, Real.cos_zero,
    Real.sin_zero, one_mul, zero_mul, sub_zero] at h4
  simp only [zero_add, DiskCovering.Energy.Analytic.TrigonometricQuadratic.affine, Real.cos_zero,
    Real.sin_zero, zero_mul, sub_zero] at h2
  have hAbs4 : |t| ^ 4 = t ^ 4 := by
    calc
      |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
      _ = (t ^ 2) ^ 2 := by rw [sq_abs]
      _ = t ^ 4 := by ring
  rw [hAbs4] at h4
  rw [sq_abs] at h2
  have hT0 : 0 ≤ T := (abs_nonneg t).trans hT
  have ht2 : t ^ 2 ≤ T ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg t) hT0).2 hT
    simpa only [sq_abs] using h
  have ht4 := mul_le_mul_of_nonneg_right ht2 (sq_nonneg t)
  have h4up := (abs_le.mp h4).2
  have h2lo := (abs_le.mp h2).1
  constructor <;> nlinarith

/-- No sign assumption on the actual cosine is required. Its positive
upper part pays precisely the quartic loss. -/
theorem cosine_scaled_lower {c cLo cHi T t : ℝ}
    (hcLo : cLo ≤ c) (hcHi : c ≤ cHi) (hT : |t| ≤ T) :
    (cLo - max cHi 0 * T ^ 2 / 12) * t ^ 2 ≤
      c * (2 * (1 - Real.cos t)) := by
  obtain ⟨hlo, hhi⟩ := cosine_remainder_bounds hT
  let d : ℝ := t ^ 2 - 2 * (1 - Real.cos t)
  have hd0 : 0 ≤ d := by dsimp [d]; linarith
  have hdHi : d ≤ T ^ 2 * t ^ 2 / 12 := by dsimp [d]; nlinarith
  have hpos : 0 ≤ max cHi 0 := le_max_right _ _
  have hcmp : c ≤ max cHi 0 := hcHi.trans (le_max_left _ _)
  have hm1 := mul_le_mul_of_nonneg_right hcLo (sq_nonneg t)
  have hm2 := mul_le_mul_of_nonneg_right hcmp hd0
  have hm3 := mul_le_mul_of_nonneg_left hdHi hpos
  dsimp [d] at hm2 hm3
  nlinarith

theorem sine_scaled_lower_nonneg {s sHi lo hi t : ℝ}
    (hs : 0 ≤ s) (hsHi : s ≤ sHi)
    (hlo : lo ≤ t) (hhi : t ≤ hi) (hlo0 : lo ≤ 0) (hhi0 : 0 ≤ hi) :
    -(sHi * hi / 3) * t ^ 2 ≤ s * (2 * (Real.sin t - t)) := by
  have hb := (sine_remainder_bounds hlo hhi hlo0 hhi0).1
  have hm := mul_le_mul_of_nonneg_left hb hs
  have hp := mul_le_mul_of_nonneg_right hsHi (mul_nonneg hhi0 (sq_nonneg t))
  nlinarith

theorem sine_scaled_lower_nonpos {s sLo lo hi t : ℝ}
    (hs : s ≤ 0) (hsLo : sLo ≤ s)
    (hlo : lo ≤ t) (hhi : t ≤ hi) (hlo0 : lo ≤ 0) (hhi0 : 0 ≤ hi) :
    -(sLo * lo / 3) * t ^ 2 ≤ s * (2 * (Real.sin t - t)) := by
  have hb := (sine_remainder_bounds hlo hhi hlo0 hhi0).2
  have hm := mul_le_mul_of_nonpos_left hb hs
  have hp := mul_le_mul_of_nonneg_right hsLo
    (mul_nonneg (neg_nonneg.mpr hlo0) (sq_nonneg t))
  nlinarith

def remainder (a t : ℝ) : ℝ :=
  2 * (1 - Real.cos (a + t)) - 2 * (1 - Real.cos a) - 2 * Real.sin a * t

theorem remainder_identity (a t : ℝ) : remainder a t =
    Real.cos a * (2 * (1 - Real.cos t)) +
      Real.sin a * (2 * (Real.sin t - t)) := by
  rw [remainder, Real.cos_add]
  ring

theorem pair_lower_nonneg_sine {a cLo cHi sHi T lo hi t : ℝ}
    (hcLo : cLo ≤ Real.cos a) (hcHi : Real.cos a ≤ cHi)
    (hs : 0 ≤ Real.sin a) (hsHi : Real.sin a ≤ sHi)
    (hT : |t| ≤ T) (hlo : lo ≤ t) (hhi : t ≤ hi)
    (hlo0 : lo ≤ 0) (hhi0 : 0 ≤ hi) :
    (cLo - max cHi 0 * T ^ 2 / 12 - sHi * hi / 3) * t ^ 2 ≤ remainder a t := by
  rw [remainder_identity]
  have hc := cosine_scaled_lower hcLo hcHi hT
  have hs' := sine_scaled_lower_nonneg hs hsHi hlo hhi hlo0 hhi0
  nlinarith

theorem pair_lower_nonpos_sine {a cLo cHi sLo T lo hi t : ℝ}
    (hcLo : cLo ≤ Real.cos a) (hcHi : Real.cos a ≤ cHi)
    (hs : Real.sin a ≤ 0) (hsLo : sLo ≤ Real.sin a)
    (hT : |t| ≤ T) (hlo : lo ≤ t) (hhi : t ≤ hi)
    (hlo0 : lo ≤ 0) (hhi0 : 0 ≤ hi) :
    (cLo - max cHi 0 * T ^ 2 / 12 - sLo * lo / 3) * t ^ 2 ≤ remainder a t := by
  rw [remainder_identity]
  have hc := cosine_scaled_lower hcLo hcHi hT
  have hs' := sine_scaled_lower_nonpos hs hsLo hlo hhi hlo0 hhi0
  nlinarith

def coefficientLower (kLo kHi m : ℝ) : ℝ :=
  if 0 ≤ m then kLo * m else kHi * m

theorem coefficientLower_le {k kLo kHi m : ℝ}
    (hlo : kLo ≤ k) (hhi : k ≤ kHi) : coefficientLower kLo kHi m ≤ k * m := by
  unfold coefficientLower
  split_ifs with hm
  · exact mul_le_mul_of_nonneg_right hlo hm
  · exact mul_le_mul_of_nonpos_right hhi (lt_of_not_ge hm).le

theorem weighted_pair_lower {a t k kLo kHi m : ℝ}
    (hk : 0 ≤ k) (hlo : kLo ≤ k) (hhi : k ≤ kHi)
    (hm : m * t ^ 2 ≤ remainder a t) :
    coefficientLower kLo kHi m * t ^ 2 ≤ k * remainder a t := by
  have hw := mul_le_mul_of_nonneg_right (coefficientLower_le (m := m) hlo hhi) (sq_nonneg t)
  have he := mul_le_mul_of_nonneg_left hm hk
  nlinarith

def pairEnergy {E : Type*} [Fintype E] (k a : E → ℝ) : ℝ :=
  ∑ e, 2 * k e * (1 - Real.cos (a e))

/-- The actual zero linear term must be supplied as an equality. No
interval containing zero can discharge it. After that equality, all pair
minorants sum to the one quadratic form on the shared angle vector. -/
theorem energy_lower_of_pair_support {E : Type*} [Fintype E]
    (k kLo kHi a t m : E → ℝ)
    (hk : ∀ e, 0 ≤ k e) (hkLo : ∀ e, kLo e ≤ k e) (hkHi : ∀ e, k e ≤ kHi e)
    (hpair : ∀ e, m e * (t e) ^ 2 ≤ remainder (a e) (t e))
    (hstationary : ∑ e, 2 * k e * Real.sin (a e) * t e = 0) :
    pairEnergy k a + ∑ e, coefficientLower (kLo e) (kHi e) (m e) * (t e) ^ 2 ≤
      pairEnergy k (fun e => a e + t e) := by
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun e _ => weighted_pair_lower (hk e) (hkLo e) (hkHi e) (hpair e))
  have hid : (∑ e, k e * remainder (a e) (t e)) =
      pairEnergy k (fun e => a e + t e) - pairEnergy k a -
        ∑ e, 2 * k e * Real.sin (a e) * t e := by
    calc
      _ = ∑ e, (2 * k e * (1 - Real.cos (a e + t e)) -
          2 * k e * (1 - Real.cos (a e)) - 2 * k e * Real.sin (a e) * t e) := by
        apply Finset.sum_congr rfl
        intro e _
        unfold remainder
        ring
      _ = _ := by simp only [Finset.sum_sub_distrib, pairEnergy]
  rw [hid, hstationary, sub_zero] at hsum
  linarith

end
end DiskCovering.Energy.Analytic.AnchoredTaylor
