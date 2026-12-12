module

public import DiskCovering.N26.Lower.Candidate.Hessian.Phase
public import DiskCovering.Energy.Analytic.AnchoredTaylorSeventh

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.Hessian
open Set
open scoped BigOperators
noncomputable section

def cheb : Nat → ℝ → ℝ
  | 0, _ => 1
  | 1, y => y
  | n+2, y => 2*y*cheb (n+1) y - cheb n y

theorem cheb_cos (n : Nat) (t : ℝ) : cheb n (Real.cos t) = Real.cos (n*t) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [cheb]
    | succ n =>
      cases n with
      | zero => simp [cheb]
      | succ n =>
        rw [cheb, ih (n+1) (by omega), ih n (by omega)]
        have hplus : ((n+2 : Nat) : ℝ)*t = ((n+1 : Nat) : ℝ)*t+t := by push_cast; ring
        have hminus : (n:ℝ)*t = ((n+1 : Nat) : ℝ)*t-t := by push_cast; ring
        rw [hplus, hminus, Real.cos_add, Real.cos_sub]
        ring

theorem cheb_abs (n : Nat) {y : ℝ} (hy : |y| ≤ 1) : |cheb n y| ≤ 1 := by
  have h := abs_le.mp hy
  calc
    |cheb n y| = |cheb n (Real.cos (Real.arccos y))| := by
      rw [Real.cos_arccos h.1 h.2]
    _ = |Real.cos (n*Real.arccos y)| := by rw [cheb_cos]
    _ ≤ 1 := Real.abs_cos_le_one _

def powerWeight (k j : Nat) : ℝ :=
  if 2*j ≤ k then (k.choose j : ℝ)/(2^k) * (if k = 2*j then 1 else 2) else 0

set_option maxHeartbeats 8000000 in
/-- The actual truncation degree is four and the raw Taylor degree is sixteen.
    Check the complete change of basis symbolically once for each exponent. -/
theorem power_cheb (k : Fin 17) (y : ℝ) :
    y^k.val = ∑ j : Fin 9, powerWeight k.val j.val * cheb (k.val-2*j.val) y := by
  fin_cases k <;> norm_num [Fin.sum_univ_succ, powerWeight, cheb, Nat.choose] <;> ring

theorem cheb_tail (A : Fin 17 → ℝ) {y : ℝ} (hy : |y| ≤ 1) :
    |(∑ k, A k*cheb k.val y) -
        ∑ k, if k.val ≤ 4 then A k*cheb k.val y else 0| ≤
      ∑ k, if 4 < k.val then |A k| else 0 := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro k _
  by_cases h : k.val ≤ 4
  · simp [h, Nat.not_lt.mpr h]
  · simp only [h, ite_false, Nat.lt_of_not_ge h, ite_true, sub_zero, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (cheb_abs _ hy)

def cosPoly16 (t : ℝ) : ℝ := 1-t^2/2+t^4/24-t^6/720+t^8/40320-t^10/3628800+t^12/479001600-t^14/87178291200+t^16/20922789888000

set_option maxHeartbeats 6000000 in
private theorem cos_mean16 {t : ℝ} (ht : (0 : ℝ) ≠ t) :
    taylorWithinEval Real.cos 16 (uIcc 0 t) 0 t = cosPoly16 t := by
  have hd (j : ℕ) : iteratedDerivWithin j Real.cos (uIcc 0 t) 0 =
      iteratedDeriv j Real.cos 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht)
      Real.contDiff_cos.contDiffAt left_mem_uIcc
  rw [show 16 = 15+1 from rfl, taylorWithinEval_succ,
    show 15 = 14+1 from rfl, taylorWithinEval_succ,
    show 14 = 13+1 from rfl, taylorWithinEval_succ,
    show 13 = 12+1 from rfl, taylorWithinEval_succ,
    show 12 = 11+1 from rfl, taylorWithinEval_succ,
    show 11 = 10+1 from rfl, taylorWithinEval_succ,
    show 10 = 9+1 from rfl, taylorWithinEval_succ,
    show 9 = 8+1 from rfl, taylorWithinEval_succ,
    show 8 = 7+1 from rfl, taylorWithinEval_succ,
    show 7 = 6+1 from rfl, taylorWithinEval_succ,
    show 6 = 5+1 from rfl, taylorWithinEval_succ,
    show 5 = 4+1 from rfl, taylorWithinEval_succ,
    show 4 = 3+1 from rfl, taylorWithinEval_succ,
    show 3 = 2+1 from rfl, taylorWithinEval_succ,
    show 2 = 1+1 from rfl, taylorWithinEval_succ,
    show 1 = 0+1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval]
  simp only [hd]
  norm_num [iteratedDeriv_succ, Real.deriv_cos, Real.deriv_sin, deriv_neg, cosPoly16, Nat.factorial]; ring

set_option maxHeartbeats 3000000 in
theorem cos_error16 (t : ℝ) : |Real.cos t - cosPoly16 t| ≤ |t|^17/355687428096000 := by
  by_cases ht : t=0
  · simp [ht, cosPoly16]
  have hne := Ne.symm ht
  obtain ⟨z, _, hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.cos) (n := 16) hne Real.contDiff_cos.contDiffOn
  rw [cos_mean16 hne] at hz
  have hd : iteratedDeriv 17 Real.cos z = -Real.sin z := by
    norm_num [iteratedDeriv_succ, Real.deriv_cos, Real.deriv_sin, deriv_neg]
  rw [hd,sub_zero] at hz
  rw [hz,abs_div,abs_mul,abs_pow,abs_neg]
  norm_num [Nat.factorial]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one z)) (by norm_num)

def sinPoly16 (t : ℝ) : ℝ := t-t^3/6+t^5/120-t^7/5040+t^9/362880-t^11/39916800+t^13/6227020800-t^15/1307674368000

set_option maxHeartbeats 6000000 in
private theorem sin_mean16 {t : ℝ} (ht : (0 : ℝ) ≠ t) :
    taylorWithinEval Real.sin 16 (uIcc 0 t) 0 t = sinPoly16 t := by
  have hd (j : ℕ) : iteratedDerivWithin j Real.sin (uIcc 0 t) 0 =
      iteratedDeriv j Real.sin 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht)
      Real.contDiff_sin.contDiffAt left_mem_uIcc
  rw [show 16 = 15+1 from rfl, taylorWithinEval_succ,
    show 15 = 14+1 from rfl, taylorWithinEval_succ,
    show 14 = 13+1 from rfl, taylorWithinEval_succ,
    show 13 = 12+1 from rfl, taylorWithinEval_succ,
    show 12 = 11+1 from rfl, taylorWithinEval_succ,
    show 11 = 10+1 from rfl, taylorWithinEval_succ,
    show 10 = 9+1 from rfl, taylorWithinEval_succ,
    show 9 = 8+1 from rfl, taylorWithinEval_succ,
    show 8 = 7+1 from rfl, taylorWithinEval_succ,
    show 7 = 6+1 from rfl, taylorWithinEval_succ,
    show 6 = 5+1 from rfl, taylorWithinEval_succ,
    show 5 = 4+1 from rfl, taylorWithinEval_succ,
    show 4 = 3+1 from rfl, taylorWithinEval_succ,
    show 3 = 2+1 from rfl, taylorWithinEval_succ,
    show 2 = 1+1 from rfl, taylorWithinEval_succ,
    show 1 = 0+1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval]
  simp only [hd]
  norm_num [iteratedDeriv_succ, Real.deriv_cos, Real.deriv_sin, deriv_neg, sinPoly16, Nat.factorial]; ring

set_option maxHeartbeats 3000000 in
theorem sin_error16 (t : ℝ) : |Real.sin t - sinPoly16 t| ≤ |t|^17/355687428096000 := by
  by_cases ht : t=0
  · simp [ht, sinPoly16]
  have hne := Ne.symm ht
  obtain ⟨z, _, hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.sin) (n := 16) hne Real.contDiff_sin.contDiffOn
  rw [sin_mean16 hne] at hz
  have hd : iteratedDeriv 17 Real.sin z = Real.cos z := by
    norm_num [iteratedDeriv_succ, Real.deriv_cos, Real.deriv_sin, deriv_neg]
  rw [hd,sub_zero] at hz
  rw [hz,abs_div,abs_mul,abs_pow]
  norm_num [Nat.factorial]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one z)) (by norm_num)

end
end DiskCovering.N26.Lower.Candidate.Hessian
