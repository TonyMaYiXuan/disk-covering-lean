module

public import DiskCovering.Energy.Analytic.AnchoredTaylor

@[expose] public section

/-! Division-free seventh-degree support for the shifted trigonometric
remainder. Taylor orders nine and ten at zero retain the first vanishing
coefficient and give exactly the two tails used by the original angular
remainder checker. The proof holds on the whole real line and includes
t=0; no removable quotient or strict subdivision boundary is used. -/
namespace DiskCovering.Energy.Analytic.AnchoredTaylorSeventh

open Set
noncomputable section

def cosinePolynomial (t : ℝ) : ℝ :=
  1-t^2/2+t^4/24-t^6/720+t^8/40320

def sinePolynomial (t : ℝ) : ℝ :=
  t-t^3/6+t^5/120-t^7/5040+t^9/362880

def seventh (c s t : ℝ) : ℝ :=
  c-s*t/3-c*t^2/12+s*t^3/60+c*t^4/360-s*t^5/2520-
    c*t^6/20160+s*t^7/181440

private theorem taylor_cos_nine_eq (t : ℝ) (ht : (0 : ℝ) ≠ t) :
    taylorWithinEval Real.cos 9 (uIcc 0 t) 0 t = cosinePolynomial t := by
  have hder (j : ℕ) : iteratedDerivWithin j Real.cos (uIcc 0 t) 0 =
      iteratedDeriv j Real.cos 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht)
      Real.contDiff_cos.contDiffAt left_mem_uIcc
  rw [show 9 = 8+1 from rfl, taylorWithinEval_succ,
    show 8 = 7+1 from rfl, taylorWithinEval_succ,
    show 7 = 6+1 from rfl, taylorWithinEval_succ,
    show 6 = 5+1 from rfl, taylorWithinEval_succ,
    show 5 = 4+1 from rfl, taylorWithinEval_succ,
    show 4 = 3+1 from rfl, taylorWithinEval_succ,
    show 3 = 2+1 from rfl, taylorWithinEval_succ,
    show 2 = 1+1 from rfl, taylorWithinEval_succ,
    show 1 = 0+1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval]
  simp only [hder]
  norm_num [iteratedDeriv_succ, Real.deriv_cos, Real.deriv_sin,
    deriv_neg, cosinePolynomial, Nat.factorial]; ring

private theorem taylor_sin_ten_eq (t : ℝ) (ht : (0 : ℝ) ≠ t) :
    taylorWithinEval Real.sin 10 (uIcc 0 t) 0 t = sinePolynomial t := by
  have hder (j : ℕ) : iteratedDerivWithin j Real.sin (uIcc 0 t) 0 =
      iteratedDeriv j Real.sin 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht)
      Real.contDiff_sin.contDiffAt left_mem_uIcc
  rw [show 10 = 9+1 from rfl, taylorWithinEval_succ,
    show 9 = 8+1 from rfl, taylorWithinEval_succ,
    show 8 = 7+1 from rfl, taylorWithinEval_succ,
    show 7 = 6+1 from rfl, taylorWithinEval_succ,
    show 6 = 5+1 from rfl, taylorWithinEval_succ,
    show 5 = 4+1 from rfl, taylorWithinEval_succ,
    show 4 = 3+1 from rfl, taylorWithinEval_succ,
    show 3 = 2+1 from rfl, taylorWithinEval_succ,
    show 2 = 1+1 from rfl, taylorWithinEval_succ,
    show 1 = 0+1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval]
  simp only [hder]
  norm_num [iteratedDeriv_succ, Real.deriv_cos, Real.deriv_sin,
    deriv_neg, sinePolynomial, Nat.factorial]; ring

theorem cosine_error (t : ℝ) :
    |Real.cos t-cosinePolynomial t| ≤ |t|^10/3628800 := by
  by_cases ht : t=0
  · simp [ht,cosinePolynomial]
  have hne : (0 : ℝ) ≠ t := Ne.symm ht
  obtain ⟨z,_,hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.cos) (n := 9) hne Real.contDiff_cos.contDiffOn
  rw [taylor_cos_nine_eq t hne] at hz
  have hd : iteratedDeriv 10 Real.cos z = -Real.cos z := by
    norm_num [iteratedDeriv_succ,Real.deriv_cos,Real.deriv_sin,deriv_neg]
  rw [hd,sub_zero] at hz
  rw [hz,abs_div,abs_mul,abs_pow,abs_neg]
  norm_num [Nat.factorial]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one z)) (by norm_num)

theorem sine_error (t : ℝ) :
    |Real.sin t-sinePolynomial t| ≤ |t|^11/39916800 := by
  by_cases ht : t=0
  · simp [ht,sinePolynomial]
  have hne : (0 : ℝ) ≠ t := Ne.symm ht
  obtain ⟨z,_,hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.sin) (n := 10) hne Real.contDiff_sin.contDiffOn
  rw [taylor_sin_ten_eq t hne] at hz
  have hd : iteratedDeriv 11 Real.sin z = -Real.cos z := by
    norm_num [iteratedDeriv_succ,Real.deriv_cos,Real.deriv_sin,deriv_neg]
  rw [hd,sub_zero] at hz
  rw [hz,abs_div,abs_mul,abs_pow,abs_neg]
  norm_num [Nat.factorial]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one z)) (by norm_num)

theorem seventh_identity (c s t : ℝ) :
    seventh c s t*t^2 = c*(2*(1-cosinePolynomial t))+
      s*(2*(sinePolynomial t-t)) := by
  unfold seventh cosinePolynomial sinePolynomial
  ring

theorem seventh_error (c s t : ℝ) :
    |c*(2*(1-Real.cos t))+s*(2*(Real.sin t-t))-seventh c s t*t^2| ≤
      |c| *|t|^10/1814400+|s| *|t|^11/19958400 := by
  have hc : |2*(cosinePolynomial t-Real.cos t)| ≤ |t|^10/1814400 := by
    calc
      _ = 2*|Real.cos t-cosinePolynomial t| := by
        rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2),abs_sub_comm]
      _ ≤ 2*(|t|^10/3628800) :=
        mul_le_mul_of_nonneg_left (cosine_error t) (by norm_num)
      _ = _ := by ring
  have hs : |2*(Real.sin t-sinePolynomial t)| ≤ |t|^11/19958400 := by
    calc
      _ = 2*|Real.sin t-sinePolynomial t| := by
        rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]
      _ ≤ 2*(|t|^11/39916800) :=
        mul_le_mul_of_nonneg_left (sine_error t) (by norm_num)
      _ = _ := by ring
  calc
    _ = |c*(2*(cosinePolynomial t-Real.cos t))+
        s*(2*(Real.sin t-sinePolynomial t))| := by
      rw [seventh_identity]
      congr 1
      ring
    _ ≤ |c*(2*(cosinePolynomial t-Real.cos t))|+
        |s*(2*(Real.sin t-sinePolynomial t))| := abs_add_le _ _
    _ = |c| *|2*(cosinePolynomial t-Real.cos t)|+
        |s| *|2*(Real.sin t-sinePolynomial t)| := by simp only [abs_mul]
    _ ≤ |c| *(|t|^10/1814400)+|s| *(|t|^11/19958400) :=
      add_le_add (mul_le_mul_of_nonneg_left hc (abs_nonneg c))
        (mul_le_mul_of_nonneg_left hs (abs_nonneg s))
    _ = _ := by ring

/-- This is the exact original eighth/ninth quotient tail, obtained
without division by t. Every closed endpoint, including t=0, is covered. -/
theorem remainder_seventh_lower {c s T t : ℝ} (hT : |t|≤T) :
    (seventh c s t-(|c| *T^8/1814400+|s| *T^9/19958400))*t^2 ≤
      c*(2*(1-Real.cos t))+s*(2*(Real.sin t-t)) := by
  have h8 : |t|^8 ≤ T^8 := pow_le_pow_left₀ (abs_nonneg t) hT 8
  have h9 : |t|^9 ≤ T^9 := pow_le_pow_left₀ (abs_nonneg t) hT 9
  have h10 : |t|^10 ≤ T^8*t^2 := by
    calc
      |t|^10 = |t|^8*|t|^2 := by ring
      _ = |t|^8*t^2 := by rw [sq_abs]
      _ ≤ T^8*t^2 := mul_le_mul_of_nonneg_right h8 (sq_nonneg t)
  have h11 : |t|^11 ≤ T^9*t^2 := by
    calc
      |t|^11 = |t|^9*|t|^2 := by ring
      _ = |t|^9*t^2 := by rw [sq_abs]
      _ ≤ T^9*t^2 := mul_le_mul_of_nonneg_right h9 (sq_nonneg t)
  have hc := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h10 (abs_nonneg c)) (by norm_num : (0 : ℝ)≤1814400)
  have hs := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h11 (abs_nonneg s)) (by norm_num : (0 : ℝ)≤19958400)
  have herr := (abs_le.mp (seventh_error c s t)).1
  nlinarith only [hc,hs,herr]

theorem anchored_remainder_seventh_lower {a T t : ℝ} (hT : |t|≤T) :
    (seventh (Real.cos a) (Real.sin a) t-
      (|Real.cos a| *T^8/1814400+|Real.sin a| *T^9/19958400))*t^2 ≤
      DiskCovering.Energy.Analytic.AnchoredTaylor.remainder a t := by
  rw [DiskCovering.Energy.Analytic.AnchoredTaylor.remainder_identity]
  exact remainder_seventh_lower hT


end
end DiskCovering.Energy.Analytic.AnchoredTaylorSeventh
