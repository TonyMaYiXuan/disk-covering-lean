module

public import DiskCovering.Energy.Analytic.ThreeArcsinAlgebra
meta import DiskCovering.Energy.Analytic.ThreeArcsinAlgebra
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! A full-interval replacement for a grid of three inverse-sine bounds.
The real function is monotone on `[0,3/7]` by the polynomial sign proof
in `ThreeArcsinAlgebra`. Only three endpoint sine inequalities are finite
obligations. Their rational constants are not values sampled along a grid. -/
namespace DiskCovering.Energy.Analytic.ThreeArcsinComparison

noncomputable section

def value (x : ℝ) : ℝ := Real.arcsin (2*x)+Real.arcsin x-Real.arcsin (x/(1-x))
def first (x : ℝ) : ℝ :=
  2/Real.sqrt (1-4*x^2)+1/Real.sqrt (1-x^2)-1/((1-x)*Real.sqrt (1-2*x))

theorem hasDerivAt_value {x : ℝ} (hx0 : 0≤x) (hx1 : x≤3/7) :
    HasDerivAt value (first x) x := by
  have hden : 0<1-x := by linarith
  have hquot0 : 0≤x/(1-x) := div_nonneg hx0 hden.le
  have hquot1 : x/(1-x)<1 := (div_lt_one hden).2 (by linarith)
  have hroot : 0<Real.sqrt (1-2*x) := Real.sqrt_pos.2 (by linarith)
  have hrad : 1-(x/(1-x))^2=(1-2*x)/(1-x)^2 := by
    field_simp [hden.ne']
    ring
  have hsqrt : Real.sqrt (1-(x/(1-x))^2)=Real.sqrt (1-2*x)/(1-x) := by
    rw [hrad,Real.sqrt_div (by linarith : 0≤1-2*x),Real.sqrt_sq hden.le]
  have harg : HasDerivAt (fun y : ℝ => y/(1-y)) (1/(1-x)^2) x := by
    have h := (hasDerivAt_id x).div ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)) hden.ne'
    change HasDerivAt (fun y : ℝ => y/(1-y)) ((1*(1-x)-x*(0-1))/(1-x)^2) x at h
    convert h using 1
    ring
  have hA := (Real.hasDerivAt_arcsin (x:=2*x) (by linarith) (by linarith)).comp x
    ((hasDerivAt_id x).const_mul 2)
  have hB := Real.hasDerivAt_arcsin (x:=x) (by linarith) (by linarith)
  have hC := (Real.hasDerivAt_arcsin (x:=x/(1-x)) (by linarith) (by linarith)).comp x harg
  have h := (hA.add hB).sub hC
  simp only [mul_one] at h
  change HasDerivAt value
    ((1/Real.sqrt (1-(2*x)^2))*2+1/Real.sqrt (1-x^2)-
      (1/Real.sqrt (1-(x/(1-x))^2))*(1/(1-x)^2)) x at h
  have hCcoef : (1/Real.sqrt (1-(x/(1-x))^2))*(1/(1-x)^2)=
      1/((1-x)*Real.sqrt (1-2*x)) := by
    rw [hsqrt]
    field_simp [hden.ne',hroot.ne']
  have he : (1/Real.sqrt (1-(2*x)^2))*2+1/Real.sqrt (1-x^2)-
      (1/Real.sqrt (1-(x/(1-x))^2))*(1/(1-x)^2)=first x := by
    rw [show (2*x)^2=4*x^2 by ring,hCcoef]
    unfold first
    ring
  exact he ▸ h

theorem first_nonneg {x : ℝ} (hx0 : 0≤x) (hx1 : x≤3/7) : 0≤first x := by
  have hb := reciprocal_bound hx0 hx1
  have harg : 0<1-x^2 := by
    have hp := mul_pos (show 0<1-x by linarith) (show 0<1+x by linarith)
    nlinarith
  have hs : Real.sqrt (1-x^2)≤1 := by
    have hsq := Real.sq_sqrt harg.le
    have hn := Real.sqrt_nonneg (1-x^2)
    nlinarith [sq_nonneg x]
  have hinv : 1≤1/Real.sqrt (1-x^2) := by
    apply (le_div_iff₀ (Real.sqrt_pos.2 harg)).mpr
    simpa only [one_mul] using hs
  unfold first
  linarith

theorem monotone_value : MonotoneOn value (Set.Icc 0 (3/7)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro x hx
    exact (hasDerivAt_value hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    have hxc : x∈Set.Icc (0:ℝ) (3/7) := interior_subset hx
    exact (hasDerivAt_value hxc.1 hxc.2).differentiableAt.differentiableWithinAt
  · intro x hx
    have hxc : x∈Set.Icc (0:ℝ) (3/7) := interior_subset hx
    rw [(hasDerivAt_value hxc.1 hxc.2).deriv]
    exact first_nonneg hxc.1 hxc.2

set_option maxRecDepth 100000 in
theorem endpoint_sine_checks :
    Exact.Interval.RationalTrig.checkSinTurn ((1639/5000)/2) (6/7) 2=true ∧
    Exact.Interval.RationalTrig.checkSinTurn ((141/1000)/2) (3/7) 2=true ∧
    Exact.Interval.RationalTrig.checkSinTurn ((2699/10000)/2) (-2) (3/4)=true := by
  native_decide

private theorem argument_eq (a : ℚ) :
    2*Real.pi*((a/2:ℚ):ℝ)=Real.pi*(a:ℝ) := by push_cast; ring

private theorem arcsin_upper {x a : ℝ} (ha0 : 0≤a) (ha1 : a≤1/2)
    (hs : x≤Real.sin (Real.pi*a)) : Real.arcsin x≤Real.pi*a := by
  have h := Real.arcsin_le_arcsin hs
  rwa [Real.arcsin_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])] at h

private theorem arcsin_lower {x a : ℝ} (ha0 : 0≤a) (ha1 : a≤1/2)
    (hs : Real.sin (Real.pi*a)≤x) : Real.pi*a≤Real.arcsin x := by
  have h := Real.arcsin_le_arcsin hs
  rwa [Real.arcsin_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])] at h

/-- The endpoint has a rational normalized margin 11/10000 below 1/5. -/
theorem endpoint_bound : value (3/7)≤(1989/10000)*Real.pi := by
  have hG := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ endpoint_sine_checks.1).1
  have hD := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ endpoint_sine_checks.2.1).1
  have hF := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ endpoint_sine_checks.2.2).2
  rw [argument_eq] at hG hD hF
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at hG hD hF
  have hGu := arcsin_upper (by norm_num : (0:ℝ)≤1639/5000) (by norm_num) hG
  have hDu := arcsin_upper (by norm_num : (0:ℝ)≤141/1000) (by norm_num) hD
  have hFl := arcsin_lower (by norm_num : (0:ℝ)≤2699/10000) (by norm_num) hF
  norm_num only [value,show 2*(3/7:ℝ)=6/7 by norm_num,
    show (3/7:ℝ)/(1-3/7)=3/4 by norm_num]
  linarith

/-- Every real point of the same complete interval, not just its endpoint. -/
theorem full_interval {x : ℝ} (hx0 : 0≤x) (hx1 : x≤3/7) :
    Real.arcsin (2*x)/Real.pi+Real.arcsin x/Real.pi≤
      Real.arcsin (x/(1-x))/Real.pi+1/5 := by
  have h := (monotone_value ⟨hx0,hx1⟩ (by norm_num : (3/7:ℝ)∈Set.Icc 0 (3/7)) hx1).trans
    endpoint_bound
  have hmargin : (1989/10000:ℝ)*Real.pi≤Real.pi/5 := by nlinarith [Real.pi_pos]
  have hnum : Real.arcsin (2*x)+Real.arcsin x≤Real.arcsin (x/(1-x))+Real.pi/5 := by
    unfold value at h
    linarith
  have hd := div_le_div_of_nonneg_right hnum Real.pi_pos.le
  have he : (Real.arcsin (x/(1-x))+Real.pi/5)/Real.pi=
      Real.arcsin (x/(1-x))/Real.pi+1/5 := by
    field_simp [Real.pi_ne_zero]
  simpa only [he,add_div] using hd

/-- A real owner radius, with no assumption that it realizes a lower root. -/
theorem radial {U r : ℝ} (hU : 0≤U) (hU3 : U≤3/10) (hr : 1-U≤r) :
    (Real.arcsin (2*U/r)+Real.arcsin (U/r))/Real.pi≤
      Real.arcsin (U/(r-U))/Real.pi+1/5 := by
  have hr0 : 0<r := by linarith
  have hrU : 0<r-U := by linarith
  let x : ℝ := U/r
  have hx0 : 0≤x := div_nonneg hU hr0.le
  have hx1 : x≤3/7 := by
    apply (div_le_iff₀ hr0).mpr
    linarith
  have h := full_interval hx0 hx1
  have hratio : x/(1-x)=U/(r-U) := by
    have hden : 1-U/r≠0 := (sub_pos.mpr ((div_lt_one hr0).mpr (by linarith))).ne'
    dsimp [x]
    field_simp [hr0.ne',hrU.ne',hden]
  have htwo : 2*x=2*U/r := by dsimp [x]; ring
  rw [htwo,hratio] at h
  simpa only [x,add_div] using h


end
end DiskCovering.Energy.Analytic.ThreeArcsinComparison
