module

public import DiskCovering.Energy.Analytic.TrigonometricSixth

@[expose] public section

/-! The N23 enclosure is Taylor degree twelve, transformed to Chebyshev
coordinates and then truncated to degree six. It is intentionally different
from the shared plain sixth-order Taylor bound. Only the final degree-six
polynomial is polarized, so its coefficient family has 38,760 multisets. -/
namespace DiskCovering.N23.Lower.Candidate.Chebyshev
open Set
open scoped BigOperators
noncomputable section

def T : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, u => u
  | n+2, u => 2*u*T (n+1) u-T n u

theorem T_cos (n : ℕ) (x : ℝ) : T n (Real.cos x) = Real.cos ((n : ℝ)*x) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T]
  | one => simp [T]
  | more n ih0 ih1 =>
    rw [T, ih0, ih1]
    have ha := Real.cos_add (((n : ℝ)+1)*x) x
    have hs := Real.cos_sub (((n : ℝ)+1)*x) x
    have hplus : ((n : ℝ)+1)*x+x = ((n : ℝ)+2)*x := by ring
    have hminus : ((n : ℝ)+1)*x-x = (n : ℝ)*x := by ring
    rw [hplus] at ha
    rw [hminus] at hs
    push_cast
    nlinarith only [ha, hs]

theorem T_abs_le {u : ℝ} (hu : |u| ≤ 1) (n : ℕ) : |T n u| ≤ 1 := by
  have hb := abs_le.mp hu
  have hc := Real.cos_arccos hb.1 hb.2
  rw [← hc, T_cos]
  exact Real.abs_cos_le_one _

def taylor (c z : ℝ) : ℝ :=
  Real.cos c*(1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600)-
    Real.sin c*(z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800)

private theorem taylor_cos_twelve_eq (c x : ℝ) (hx : c ≠ x) :
    taylorWithinEval Real.cos 12 (uIcc c x) c x = taylor c (x-c) := by
  have hder (j : ℕ) : iteratedDerivWithin j Real.cos (uIcc c x) c =
      iteratedDeriv j Real.cos c :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
      Real.contDiff_cos.contDiffAt left_mem_uIcc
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
  norm_num [iteratedDeriv_succ, Real.deriv_cos, Real.deriv_sin,
    deriv_neg, taylor, Nat.factorial]
  ring

theorem taylor_error (c z : ℝ) :
    |Real.cos (c+z)-taylor c z| ≤ |z|^13/6227020800 := by
  by_cases hz : z = 0
  · simp [hz, taylor]
  have hne : c ≠ c+z := by intro h; apply hz; linarith
  obtain ⟨u, _, hu⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.cos) (n := 12) hne Real.contDiff_cos.contDiffOn
  rw [taylor_cos_twelve_eq c (c+z) hne] at hu
  have hsub : c+z-c = z := by ring
  rw [hsub] at hu
  have hder13 : iteratedDeriv 13 Real.cos u = -Real.sin u := by
    norm_num [iteratedDeriv_succ, Real.deriv_cos, Real.deriv_sin, deriv_neg]
  rw [hder13] at hu
  rw [hu, abs_div, abs_mul, abs_pow, abs_neg]
  norm_num [Nat.factorial]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one u)) (by norm_num)

/-- Exact coefficients of cos(R*u)'s degree-twelve Taylor polynomial in
the T_j(u) basis. The following identities verify the small table by ring. -/
def cosCoefficient (R : ℝ) : Fin 13 → ℝ := ![
  1-R^2/4+R^4/64-R^6/2304+R^8/147456-R^10/14745600+R^12/2123366400,
  0,
  -R^2/4+R^4/48-R^6/1536+R^8/92160-R^10/8847360+R^12/1238630400,
  0,
  R^4/192-R^6/3840+R^8/184320-R^10/15482880+R^12/1981808640,
  0,
  -R^6/23040+R^8/645120-R^10/41287680+R^12/4459069440,
  0,
  R^8/5160960-R^10/185794560+R^12/14863564800,
  0,
  -R^10/1857945600+R^12/81749606400,
  0,
  R^12/980995276800]

def sinCoefficient (R : ℝ) : Fin 13 → ℝ := ![
  0,
  R-R^3/8+R^5/192-R^7/9216+R^9/737280-R^11/88473600,
  0,
  -R^3/24+R^5/384-R^7/15360+R^9/1105920-R^11/123863040,
  0,
  R^5/1920-R^7/46080+R^9/2580480-R^11/247726080,
  0,
  -R^7/322560+R^9/10321920-R^11/743178240,
  0,
  R^9/92897280-R^11/3715891200,
  0,
  -R^11/40874803200,
  0]

def cosPower (R : ℝ) : Fin 7 → ℝ := ![
  cosCoefficient R 0-cosCoefficient R 2+cosCoefficient R 4-cosCoefficient R 6,
  0,
  2*cosCoefficient R 2-8*cosCoefficient R 4+18*cosCoefficient R 6,
  0,
  8*cosCoefficient R 4-48*cosCoefficient R 6,
  0,
  32*cosCoefficient R 6]

def sinPower (R : ℝ) : Fin 7 → ℝ := ![
  0,
  sinCoefficient R 1-3*sinCoefficient R 3+5*sinCoefficient R 5,
  0,
  4*sinCoefficient R 3-20*sinCoefficient R 5,
  0,
  16*sinCoefficient R 5,
  0]

def coefficient (c R : ℝ) (j : Fin 7) : ℝ :=
  Real.cos c*cosPower R j-Real.sin c*sinPower R j

def low (c R u : ℝ) : ℝ := ∑ j : Fin 7, coefficient c R j*u^j.val

def cosTail (R u : ℝ) : ℝ :=
  ∑ j : Fin 6, cosCoefficient R ⟨j.val+7, by omega⟩*T (j.val+7) u

def sinTail (R u : ℝ) : ℝ :=
  ∑ j : Fin 6, sinCoefficient R ⟨j.val+7, by omega⟩*T (j.val+7) u

def cosError (R : ℝ) : ℝ :=
  ∑ j : Fin 6, |cosCoefficient R ⟨j.val+7, by omega⟩|

def sinError (R : ℝ) : ℝ :=
  ∑ j : Fin 6, |sinCoefficient R ⟨j.val+7, by omega⟩|

def error (c R : ℝ) : ℝ :=
  |Real.cos c| *cosError R+|Real.sin c| *sinError R+R^13/6227020800

theorem exact_decomposition (c R u : ℝ) :
    taylor c (R*u) = low c R u+Real.cos c*cosTail R u-Real.sin c*sinTail R u := by
  simp [taylor, low, coefficient, cosPower, sinPower, cosTail, sinTail,
    cosCoefficient, sinCoefficient, Fin.sum_univ_succ, T]
  ring

theorem tail_bound (b : Fin 13 → ℝ) {u : ℝ} (hu : |u| ≤ 1) :
    |∑ j : Fin 6, b ⟨j.val+7, by omega⟩*T (j.val+7) u| ≤
      ∑ j : Fin 6, |b ⟨j.val+7, by omega⟩| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (T_abs_le hu _)

/-- This is precisely the scalar remainder used by the offline certificate generator:
the discarded Chebyshev coefficients plus the thirteenth Taylor remainder. -/
theorem low_error (c : ℝ) {R u : ℝ} (hR : 0 ≤ R) (hu : |u| ≤ 1) :
    |Real.cos (c+R*u)-low c R u| ≤ error c R := by
  have hRu : |R*u| ≤ R := by
    rw [abs_mul, abs_of_nonneg hR]
    exact mul_le_of_le_one_right hR hu
  have ht : |Real.cos (c+R*u)-taylor c (R*u)| ≤ R^13/6227020800 := by
    refine (taylor_error c (R*u)).trans ?_
    gcongr
  have hc : |cosTail R u| ≤ cosError R := tail_bound (cosCoefficient R) hu
  have hs : |sinTail R u| ≤ sinError R := tail_bound (sinCoefficient R) hu
  have hd : |taylor c (R*u)-low c R u| ≤
      |Real.cos c| *cosError R+|Real.sin c| *sinError R := by
    rw [exact_decomposition]
    have hid : low c R u+Real.cos c*cosTail R u-Real.sin c*sinTail R u-low c R u =
        Real.cos c*cosTail R u-Real.sin c*sinTail R u := by ring
    rw [hid]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
  have htriangle := abs_add_le (Real.cos (c+R*u)-taylor c (R*u))
    (taylor c (R*u)-low c R u)
  have hid : (Real.cos (c+R*u)-taylor c (R*u))+
      (taylor c (R*u)-low c R u) = Real.cos (c+R*u)-low c R u := by ring
  rw [hid] at htriangle
  unfold error
  linarith

variable {I M J : Type*} [Fintype I] [Fintype M] [Fintype J]

def polar (code : I → ℝ) (c R : ℝ) (t : Fin 6 → I) : ℝ :=
  Energy.Simplex.QuarticSimplex.polar code (coefficient c R) t

theorem representation (x code : I → ℝ) (hsum : ∑ i, x i = 1) (c R : ℝ) :
    Energy.Simplex.QuarticSimplex.average x (polar code c R) = low c R (∑ i, x i*code i) :=
  Energy.Simplex.QuarticSimplex.polar_representation x code hsum (coefficient c R)

theorem weighted_lower (x code : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 1) (a c : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hcode : ∀ i, |code i| ≤ 1) :
    Energy.Simplex.QuarticSimplex.average x
      (fun t : Fin 6 → I => -a*polar code c R t-|a| *error c R) ≤
        -a*Real.cos (c+R*(∑ i, x i*code i)) := by
  have he := low_error c hR (Energy.Simplex.QuarticSimplex.phase_abs_le x code hx hsum 1 hcode)
  have ha : |a*(Real.cos (c+R*(∑ i, x i*code i))-low c R (∑ i, x i*code i))| ≤
      |a| *error c R := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  have h := (abs_le.mp ha).2
  rw [Energy.Simplex.QuarticSimplex.average_sub, Energy.Simplex.QuarticSimplex.average_smul,
    representation x code hsum, Energy.Simplex.QuarticSimplex.average_const x hsum]
  linarith

/-- Finite coefficient positivity implies a Hessian bound over the whole
closed simplex. All six-tuples occur; any sorted-multiset checker must be
bound to this universal premise using permutation invariance. -/
theorem second_lower (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 1) (a c R : M → ℝ) (code : M → I → ℝ)
    (frequency : M → J → ℝ) (h : J → ℝ) (γ : ℝ)
    (hR : ∀ m, 0 ≤ R m) (hcode : ∀ m i, |code m i| ≤ 1)
    (hcoeff : ∀ t : Fin 6 → I,
      γ*(∑ j, h j^2) ≤
        ∑ m, (-a m*polar (code m) (c m) (R m) t-|a m| *error (c m) (R m))*
          (Energy.Analytic.CosinePolynomial.phase (frequency m) h)^2) :
    γ*(∑ j, h j^2) ≤
      ∑ m, -a m*Real.cos (c m+R m*(∑ i, x i*code m i))*
        (Energy.Analytic.CosinePolynomial.phase (frequency m) h)^2 := by
  have hp := Energy.Simplex.QuarticSimplex.average_mono x hx
    (fun _ : Fin 6 → I => γ*(∑ j, h j^2))
    (fun t => ∑ m, (-a m*polar (code m) (c m) (R m) t-|a m| *error (c m) (R m))*
      (Energy.Analytic.CosinePolynomial.phase (frequency m) h)^2) hcoeff
  rw [Energy.Simplex.QuarticSimplex.average_const x hsum, Energy.Simplex.QuarticSimplex.average_sum] at hp
  have hb (m : M) :
      Energy.Simplex.QuarticSimplex.average x (fun t : Fin 6 → I =>
        (-a m*polar (code m) (c m) (R m) t-|a m| *error (c m) (R m))*
          (Energy.Analytic.CosinePolynomial.phase (frequency m) h)^2) ≤
      -a m*Real.cos (c m+R m*(∑ i, x i*code m i))*
        (Energy.Analytic.CosinePolynomial.phase (frequency m) h)^2 := by
    have hm := mul_le_mul_of_nonneg_right
      (weighted_lower x (code m) hx hsum (a m) (c m) (hR m) (hcode m))
      (sq_nonneg (Energy.Analytic.CosinePolynomial.phase (frequency m) h))
    simpa [Energy.Simplex.QuarticSimplex.average, Finset.sum_mul, mul_assoc] using hm
  exact hp.trans (Finset.sum_le_sum (fun m _ => hb m))

end
end DiskCovering.N23.Lower.Candidate.Chebyshev
