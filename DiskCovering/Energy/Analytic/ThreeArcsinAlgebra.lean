module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-! A whole-interval polynomial proof for the derivative of
`asin(2x)+asin(x)-asin(x/(1-x))`, on `[0,3/7]`.

The positive polynomial is in a Bernstein basis after `x=3y/7`.
No subdivision, sampled value, or assumed sign of a squared expression
is used. The intermediate bridge may have either sign. -/
namespace DiskCovering.Energy.Analytic.ThreeArcsinComparison

noncomputable section

def denominatorSq (x : ℝ) : ℝ := (1-x)^2*(1-2*x)
def doubleSq (x : ℝ) : ℝ := 1-4*x^2
def bridge (x : ℝ) : ℝ := doubleSq x-denominatorSq x*(3+4*x^2)
def positivePolynomial (x : ℝ) : ℝ :=
  32-120*x+152*x^2-145*x^3+144*x^4-120*x^5+64*x^6-16*x^7

def bernstein (y : ℝ) : ℝ :=
  131766880*(1-y)^7 + 710599960*y*(1-y)^6 +
  1611455160*y^2*(1-y)^5 + 1963117625*y^3*(1-y)^4 +
  1358081060*y^4*(1-y)^3 + 511049910*y^5*(1-y)^2 +
  85915900*y^6*(1-y) + 2276545*y^7

theorem bernstein_identity (y : ℝ) :
    4117715*positivePolynomial (3*y/7)=bernstein y := by
  unfold positivePolynomial bernstein
  ring

theorem polynomial_pos {x : ℝ} (hx0 : 0≤x) (hx1 : x≤3/7) :
    0<positivePolynomial x := by
  let y : ℝ := 7*x/3
  have hy0 : 0≤y := by dsimp [y]; positivity
  have hy1 : y≤1 := by dsimp [y]; linarith
  have hyc : 0≤1-y := by linarith
  have hb : 0<bernstein y := by
    by_cases hy : y=0
    · rw [hy]
      norm_num [bernstein]
    · have hyp : 0<y := lt_of_le_of_ne hy0 (Ne.symm hy)
      unfold bernstein
      positivity
  rw [←bernstein_identity] at hb
  have he : 3*y/7=x := by dsimp [y]; ring
  rw [he] at hb
  linarith

theorem squared_bridge_identity (x : ℝ) :
    4*(doubleSq x)^2*denominatorSq x-(bridge x)^2 =
      x*(1-2*x)^2*positivePolynomial x := by
  unfold bridge doubleSq denominatorSq positivePolynomial
  ring

/-- A radical-free positive identity implies this reciprocal comparison.
The proof explicitly preserves signs at both squaring steps. -/
theorem reciprocal_bound {x : ℝ} (hx0 : 0≤x) (hx1 : x≤3/7) :
    1/((1-x)*Real.sqrt (1-2*x)) ≤ 2/Real.sqrt (1-4*x^2)+1 := by
  have hxhalf : x<1/2 := by linarith
  have hxone : x<1 := by linarith
  have hAarg : 0<1-2*x := by linarith
  have hBarg : 0<1-4*x^2 := by
    have hp := mul_pos (show 0<1-2*x by linarith) (show 0<1+2*x by linarith)
    nlinarith
  let A := (1-x)*Real.sqrt (1-2*x)
  let B := Real.sqrt (1-4*x^2)
  have hA : 0<A := mul_pos (by linarith) (Real.sqrt_pos.2 hAarg)
  have hB : 0<B := Real.sqrt_pos.2 hBarg
  have hA2 : A^2=denominatorSq x := by
    dsimp [A,denominatorSq]
    rw [mul_pow,Real.sq_sqrt hAarg.le]
  have hB2 : B^2=doubleSq x := Real.sq_sqrt hBarg.le
  have hsqrt : Real.sqrt (1-2*x)≤1 := by
    have he := Real.sq_sqrt hAarg.le
    have hp := Real.sqrt_nonneg (1-2*x)
    nlinarith
  have hA1 : A≤1 := by
    calc
      A ≤ (1-x)*1 := mul_le_mul_of_nonneg_left hsqrt (by linarith)
      _ ≤ 1 := by linarith
  have hD : 0<doubleSq x := hBarg
  have hfactor : 0≤4*(doubleSq x)^2*denominatorSq x-(bridge x)^2 := by
    rw [squared_bridge_identity]
    exact mul_nonneg (mul_nonneg hx0 (sq_nonneg _)) (polynomial_pos hx0 hx1).le
  have hsq : (bridge x)^2≤(2*doubleSq x*A)^2 := by
    have hid : (2*doubleSq x*A)^2=4*(doubleSq x)^2*denominatorSq x := by
      calc
        (2*doubleSq x*A)^2=4*(doubleSq x)^2*A^2 := by ring
        _=4*(doubleSq x)^2*denominatorSq x := by rw [hA2]
    rw [hid]
    linarith
  have hbridge : bridge x≤2*doubleSq x*A := by
    rcases le_or_gt (bridge x) 0 with h | h
    · exact h.trans (by positivity)
    · exact (sq_le_sq₀ h.le (by positivity)).mp hsq
  have hid : (B*(1-A))^2-(2*A)^2=bridge x-2*doubleSq x*A := by
    calc
      (B*(1-A))^2-(2*A)^2=B^2*(1-2*A+A^2)-4*A^2 := by ring
      _=doubleSq x*(1-2*A+denominatorSq x)-4*denominatorSq x := by rw [hB2,hA2]
      _=bridge x-2*doubleSq x*A := by unfold bridge doubleSq; ring
  have hprod : B*(1-A)≤2*A := by
    apply (sq_le_sq₀ (mul_nonneg hB.le (sub_nonneg.mpr hA1)) (by positivity)).mp
    linarith [hid,hbridge]
  have hdiv : 1-A≤2*A/B := (le_div_iff₀ hB).2 (by nlinarith [hprod])
  change 1/A≤2/B+1
  calc
    1/A=(1-A)/A+1 := by
      field_simp [hA.ne']
      ring
    _≤(2*A/B)/A+1 := by
      have h := div_le_div_of_nonneg_right hdiv hA.le
      linarith
    _=2/B+1 := by
      field_simp [hA.ne',hB.ne']

end
end DiskCovering.Energy.Analytic.ThreeArcsinComparison
