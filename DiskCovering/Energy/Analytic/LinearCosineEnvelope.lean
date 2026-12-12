module

public import DiskCovering.Energy.Analytic.TrigonometricCubic
public import DiskCovering.Energy.Analytic.CubicEnvelope
public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

namespace DiskCovering.Energy.Analytic.LinearCosineEnvelope
open scoped BigOperators
open Set Exact.Interval
noncomputable section

def value (c z : ℝ) : ℝ := Real.cos c-Real.sin c*z

private theorem taylor_one (c y : ℝ) (hne : c ≠ c+y) :
    taylorWithinEval Real.cos 1 (uIcc c (c+y)) c (c+y)=value c y := by
  have hd (j : ℕ) : iteratedDerivWithin j Real.cos (uIcc c (c+y)) c=
      iteratedDeriv j Real.cos c := iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_uIcc hne) Real.contDiff_cos.contDiffAt left_mem_uIcc
  rw [show 1=0+1 from rfl,taylorWithinEval_succ,taylor_within_zero_eval]
  simp only [hd]
  norm_num [iteratedDeriv_succ,Real.deriv_cos,Nat.factorial,value]
  ring

theorem error (c y : ℝ) : |Real.cos (c+y)-value c y| ≤ |y|^2/2 := by
  by_cases hy : y=0
  · simp [hy,value]
  have hne : c ≠ c+y := by intro h; apply hy; linarith
  obtain ⟨z,_,hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.cos) (n := 1) hne Real.contDiff_cos.contDiffOn
  rw [taylor_one c y hne,show c+y-c=y by ring] at hz
  rw [hz,abs_div,abs_mul,abs_pow]
  norm_num [iteratedDeriv_succ,Real.deriv_cos,Real.deriv_sin,Nat.factorial,abs_neg]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one z)) (by norm_num)

theorem average {I : Type*} [Fintype I] (x z : I → ℝ)
    (hs : ∑ i, x i=1) (c : ℝ) :
    value c (∑ i, x i*z i)=∑ i, x i*value c (z i) := by
  unfold value
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem upper_of_vertex_bounds {I : Type*} [Fintype I]
    (x z U : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i=1)
    (a c R : ℝ) (hz : ∀ i, |z i| ≤ R)
    (hU : ∀ i, a*value c (z i)+|a| *R^2/2 ≤ U i) :
    a*Real.cos (c+∑ i, x i*z i) ≤ ∑ i, x i*U i := by
  have havg := DiskCovering.Energy.Analytic.CubicSimplex.phase_abs_le x z hx hs R hz
  have he := error c (∑ i, x i*z i)
  have hb : |a*(Real.cos (c+∑ i, x i*z i)-value c (∑ i, x i*z i))| ≤ |a| *R^2/2 := by
    rw [abs_mul]
    calc
      _ ≤ |a| *(|∑ i, x i*z i|^2/2) := mul_le_mul_of_nonneg_left he (abs_nonneg _)
      _ ≤ |a| *(R^2/2) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) havg 2) (by norm_num)) (abs_nonneg _)
      _ = _ := by ring
  have hu := (abs_le.mp hb).2
  have hv : a*value c (∑ i, x i*z i)+|a| *R^2/2 ≤ ∑ i, x i*U i := by
    calc
      _ = ∑ i, x i*(a*value c (z i)+|a| *R^2/2) := by
        rw [average x z hs]
        simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hs,one_mul]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hU i) (hx i)
  nlinarith only [hu,hv]

def valueBounds (co si R : Bounds) (code : ℚ) : Bounds :=
  subBounds co (mulBounds si (scaleBounds R code))

def vertexUpper (a code : ℚ) (co si R : Bounds) : ℚ :=
  (scaleBounds (valueBounds co si R code) a).hi+|a| *R.hi^2/2

theorem vertexUpper_sound (a code : ℚ) {c r : ℝ} {co si R : Bounds}
    (hco : Contains co (Real.cos c)) (hsi : Contains si (Real.sin c))
    (hR : Contains R r) (h0 : 0 ≤ r) :
    (a : ℝ)*value c (r*(code : ℝ))+|(a : ℝ)| *r^2/2 ≤
      (vertexUpper a code co si R : ℝ) := by
  have hv := (scaleBounds_contains
    (subBounds_contains hco (mulBounds_contains hsi (scaleBounds_contains hR code))) a).2
  have hp : r^2 ≤ (R.hi : ℝ)^2 := pow_le_pow_left₀ h0 hR.2 2
  have he := mul_le_mul_of_nonneg_left hp (abs_nonneg (a : ℝ))
  unfold vertexUpper
  push_cast
  dsimp only [value, valueBounds]
  nlinarith only [hv,he]

end
end DiskCovering.Energy.Analytic.LinearCosineEnvelope
