module

public import DiskCovering.N28.Lower.Candidate.Bernstein.ChebyshevData
public import DiskCovering.Energy.Analytic.QuadraticSimplex

@[expose] public section

namespace DiskCovering.N28.Lower.Candidate.Bernstein.Chebyshev
open Set Energy.Analytic.QuadraticSimplex
open scoped BigOperators
noncomputable section

private theorem T_cos (a : ℝ) (n : ℕ) : T (Real.cos a) n = Real.cos ((n:ℝ)*a) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T]
  | one => simp [T]
  | more n ih jh =>
    rw [T,ih,jh,Real.two_mul_cos_mul_cos]
    push_cast
    rw [show a-(n+1)*a = -(n*a) by ring,Real.cos_neg,
      show a+(n+1)*a=(n+2)*a by ring]
    ring

theorem abs_T {z : ℝ} (hz : |z| ≤ 1) (n : ℕ) : |T z n| ≤ 1 := by
  let a := Real.arccos z
  have ha : Real.cos a = z := Real.cos_arccos (abs_le.mp hz).1 (abs_le.mp hz).2
  rw [←ha,T_cos]
  exact Real.abs_cos_le_one _

private theorem taylor_eq (c x : ℝ) (hne : c ≠ x) :
    taylorWithinEval Real.cos 12 (uIcc c x) c x =
    Real.cos c*cosTaylor (x-c)-Real.sin c*sinTaylor (x-c) := by
  have hder (j : ℕ) : iteratedDerivWithin j Real.cos (uIcc c x) c = iteratedDeriv j Real.cos c :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) Real.contDiff_cos.contDiffAt left_mem_uIcc
  rw [show 12 = 11+1 from rfl, taylorWithinEval_succ,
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
  simp only [hder]
  norm_num [iteratedDeriv_succ,Real.deriv_cos,Real.deriv_sin,deriv_neg,cosTaylor,sinTaylor,Nat.factorial]
  ring

theorem taylor_error (c y : ℝ) :
    |Real.cos (c+y) - (Real.cos c*cosTaylor y-Real.sin c*sinTaylor y)| ≤ |y|^13/6227020800 := by
  by_cases h : y=0
  · simp [h,cosTaylor,sinTaylor]
  have hne : c ≠ c+y := by intro H; apply h; linarith
  obtain ⟨u,_,hu⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := Real.cos) (n := 12)
    hne Real.contDiff_cos.contDiffOn
  rw [taylor_eq c (c+y) hne,show c+y-c=y by ring] at hu
  have hd : iteratedDeriv 13 Real.cos u = -Real.sin u := by
    norm_num [iteratedDeriv_succ,Real.deriv_cos,Real.deriv_sin,deriv_neg]
  rw [hd] at hu
  rw [hu,abs_div,abs_mul,abs_neg,abs_pow]
  norm_num [Nat.factorial]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one u)) (by norm_num)

private theorem term_le (R z : ℝ) (hz : |z| ≤ 1) (k : ℕ) :
    |coeff R k * T z k| ≤ |coeff R k| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_T hz k)

private theorem abs_sum_five (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  have h3 := (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)
  have h4 := (abs_add_le (a + b + c) d).trans (add_le_add h3 le_rfl)
  exact (abs_add_le (a + b + c + d) e).trans (add_le_add h4 le_rfl)

def evenQ (R z : ℝ) := coeff R 0 + coeff R 2*(2*z^2-1)
def oddQ (R z : ℝ) := coeff R 1*z

theorem cos_tail (R z : ℝ) (hz : |z| ≤ 1) :
    |cosTaylor (R*z)-evenQ R z| ≤ cosTail R := by
  have h : cosTaylor (R*z) - evenQ R z =
      coeff R 4*T z 4 + coeff R 6*T z 6 + coeff R 8*T z 8 + coeff R 10*T z 10 + coeff R 12*T z 12 := by
    rw [cos_reexpand]
    simp only [evenQ, show T z 0 = 1 from rfl, show T z 2 = 2*z*z-1 from rfl]
    ring
  rw [h]
  calc
    _ ≤ |coeff R 4*T z 4| + |coeff R 6*T z 6| + |coeff R 8*T z 8| + |coeff R 10*T z 10| + |coeff R 12*T z 12| := by
      exact abs_sum_five _ _ _ _ _
    _ ≤ _ := by
      unfold cosTail
      exact add_le_add (add_le_add (add_le_add (add_le_add (term_le R z hz 4) (term_le R z hz 6)) (term_le R z hz 8)) (term_le R z hz 10)) (term_le R z hz 12)

theorem sin_tail (R z : ℝ) (hz : |z| ≤ 1) :
    |sinTaylor (R*z)-oddQ R z| ≤ sinTail R := by
  have h : sinTaylor (R*z) - oddQ R z =
      coeff R 3*T z 3 + coeff R 5*T z 5 + coeff R 7*T z 7 + coeff R 9*T z 9 + coeff R 11*T z 11 := by
    rw [sin_reexpand]
    simp only [oddQ, show T z 1 = z from rfl]
    ring
  rw [h]
  calc
    _ ≤ |coeff R 3*T z 3| + |coeff R 5*T z 5| + |coeff R 7*T z 7| + |coeff R 9*T z 9| + |coeff R 11*T z 11| := by
      exact abs_sum_five _ _ _ _ _
    _ ≤ _ := by
      unfold sinTail
      exact add_le_add (add_le_add (add_le_add (add_le_add (term_le R z hz 3) (term_le R z hz 5)) (term_le R z hz 7)) (term_le R z hz 9)) (term_le R z hz 11)

def err (R c : ℝ) :=
  |Real.cos c| * (cosTail R + R^13/6227020800) +
  |Real.sin c| * (sinTail R + R^13/6227020800)

theorem uniform_error {R z : ℝ} (hR : 0 ≤ R) (hz : |z| ≤ 1) (c : ℝ) :
    |Real.cos (c+R*z) - (Real.cos c*evenQ R z-Real.sin c*oddQ R z)| ≤ err R c := by
  have hab : |R*z| ≤ R := by simpa [abs_mul,abs_of_nonneg hR] using mul_le_mul_of_nonneg_left hz hR
  have hpow := div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hab 13) (by norm_num : (0:ℝ) ≤ 6227020800)
  have hc := (taylor_error 0 (R*z)).trans hpow
  simp only [zero_add,Real.cos_zero,Real.sin_zero,one_mul,zero_mul,sub_zero] at hc
  have hs := (taylor_error (Real.pi/2) (R*z)).trans hpow
  simp only [Real.cos_add,Real.cos_pi_div_two,Real.sin_pi_div_two,zero_mul,one_mul,zero_sub] at hs
  have hs' : |Real.sin (R*z)-sinTaylor (R*z)| ≤ R^13/6227020800 := by
    rwa [show -Real.sin (R*z) - -sinTaylor (R*z) = -(Real.sin (R*z)-sinTaylor (R*z)) by ring,
      abs_neg] at hs
  have Hc := (abs_sub_le (Real.cos (R*z)) (cosTaylor (R*z)) (evenQ R z)).trans
    (add_le_add hc (cos_tail R z hz))
  have Hs := (abs_sub_le (Real.sin (R*z)) (sinTaylor (R*z)) (oddQ R z)).trans
    (add_le_add hs' (sin_tail R z hz))
  rw [Real.cos_add,show Real.cos c*Real.cos (R*z)-Real.sin c*Real.sin (R*z)-
    (Real.cos c*evenQ R z-Real.sin c*oddQ R z) =
    Real.cos c*(Real.cos (R*z)-evenQ R z)-Real.sin c*(Real.sin (R*z)-oddQ R z) by ring]
  apply (abs_sub_le _ 0 _).trans
  simp only [sub_zero,zero_sub,abs_neg,abs_mul]
  simpa [err,add_comm] using add_le_add (mul_le_mul_of_nonneg_left Hc (abs_nonneg _))
    (mul_le_mul_of_nonneg_left Hs (abs_nonneg _))

def lowerCoeff {I : Type*} (z : I → ℝ) (a c R : ℝ) (i j : I) :=
  polar z (a*Real.cos c*(coeff R 0-coeff R 2) - |a| * err R c)
    (-a*Real.sin c*coeff R 1) (2*a*Real.cos c*coeff R 2) i j

theorem mode_lower {I : Type*} [Fintype I] (x z : I → ℝ) (a c R : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) (hz : ∀ i, |z i| ≤ 1) (hR : 0 ≤ R)
    (q : I → I → ℝ) (hq : ∀ i j, q i j ≤ lowerCoeff z a c R i j) :
    average x q ≤ a*Real.cos (c+R*∑ i,x i*z i) := by
  let S := ∑ i,x i*z i
  have h := mul_le_mul_of_nonneg_left (uniform_error hR (phase_abs_le x z hx hs 1 hz) c) (abs_nonneg a)
  rw [←abs_mul] at h
  apply (average_mono x hx q _ hq).trans
  unfold lowerCoeff
  rw [polar_representation x z hs]
  dsimp [evenQ,oddQ] at h
  linarith only [(abs_le.mp h).1]

end
end DiskCovering.N28.Lower.Candidate.Bernstein.Chebyshev
