module

public import DiskCovering.N23.Lower.Geometry.RadialIncrementRoot

@[expose] public section

/-! The normalized radial root sqrt((T(a)-3)/(T(a)-1)) is convex
on the full physical arc interval. An explicit polynomial remainder
proves the exact stronger radial-ratio bound needed by its derivative.
The denominator is T-1 throughout; the superficially similar T-2
normalization does not satisfy this convexity statement. -/
namespace DiskCovering.N23.Lower.Geometry.NormalizedRadialRoot
open Root (U U_pos upperRadiusQ)
open Energy.SupportCapacity
noncomputable section

def curvatureNumerator (T k : ℝ) : ℝ :=
  2*(T-3)*(T-1)*(T+2*k-k^3)-T*k*(1-k^2)*(4*T-10)

/-- A single exact identity on the original radial equation, with
nonnegative remainder for T>=3 and 0<=k<=1. No radial subdivision. -/
theorem curvature_identity (T k : ℝ) :
    curvatureNumerator T k =
      2*(T^2+2*T*k-15)+10*((T-3)-(1-k))^2+
      2*(1-k)^2*(4-3*(1-k))+
      2*(T-3)*((T-3)-3/2*(1-k))^2+
      (T-3)*(1-k)^2*(51/2-10*(1-k))+
      2*(T-3)^2*(1-k)^2*(3-(1-k)) := by
  unfold curvatureNumerator
  ring

theorem curvature_numerator_pos {T k : ℝ} (hT : 3≤T)
    (hk0 : 0≤k) (hk1 : k≤1) (hmass : 15<T^2+2*T*k) :
    0<curvatureNumerator T k := by
  have hu : 0≤T-3 := sub_nonneg.mpr hT
  have hv : 0≤1-k := sub_nonneg.mpr hk1
  have hv1 : 1-k≤1 := by linarith only [hk0]
  have hc1 : 0≤4-3*(1-k) := by linarith only [hv1]
  have hc2 : 0≤51/2-10*(1-k) := by linarith only [hv1]
  have hc3 : 0≤3-(1-k) := by linarith only [hv1]
  have hrest : 0≤10*((T-3)-(1-k))^2+
      2*(1-k)^2*(4-3*(1-k))+
      2*(T-3)*((T-3)-3/2*(1-k))^2+
      (T-3)*(1-k)^2*(51/2-10*(1-k))+
      2*(T-3)^2*(1-k)^2*(3-(1-k)) := by positivity
  rw [curvature_identity]
  linarith only [hmass,hrest]

theorem ratio_lower {T k : ℝ} (hT : 3≤T)
    (hk0 : 0<k) (hk1 : k<1) (hmass : 15<T^2+2*T*k) :
    4*T-10<2*(T-3)*(T-1)*radialRatio T k := by
  have hT0 : 0<T := by linarith only [hT]
  have hk2 : 0<1-k^2 := by
    have h:=mul_pos (sub_pos.mpr hk1) (show 0<1+k by linarith only [hk0])
    nlinarith only [h]
  have hn:=curvature_numerator_pos hT hk0.le hk1.le hmass
  have hden : 0<T*k*(1-k^2) := by positivity
  unfold radialRatio
  rw [←mul_div_assoc]
  apply (lt_div_iff₀ hden).mpr
  unfold curvatureNumerator at hn
  nlinarith only [hn]

theorem actual_ratio_lower {a : ℝ} (ha : a∈Set.Ioo 0 (maxArc U)) :
    4*radialT U a-10<
      2*(radialT U a-3)*(radialT U a-1)*
        radialRatio (radialT U a) (radialK U a) := by
  obtain ⟨_,_,hT,_,_,hrel⟩:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1.le,ha.2.le⟩
  obtain ⟨hk0,hk1,_⟩:=DiskCovering.N23.Lower.Geometry.EarCurvature.radial_interior ha
  have hmass : 15<(radialT U a)^2+2*radialT U a*radialK U a := by
    rw [←hrel]
    norm_num [DiskCovering.N23.Lower.Geometry.EarCurvatureData.massQ,upperRadiusQ]
  exact ratio_lower hT.le hk0 hk1 hmass

def value (a : ℝ) : ℝ := Real.sqrt ((radialT U a-3)/(radialT U a-1))
def first (a : ℝ) : ℝ := radialFirst U a/((radialT U a-1)^2*value a)
def second (a : ℝ) : ℝ :=
  ((radialT U a-3)*(radialT U a-1)*radialSecond U a-
      (2*radialT U a-5)*(radialFirst U a)^2)/
    ((radialT U a-3)*(radialT U a-1)^3*value a)
def tangent (a₀ a : ℝ) : ℝ := value a₀+first a₀*(a-a₀)

theorem value_pos {a : ℝ} (ha : a∈physicalDomain U) : 0<value a := by
  have hT:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  unfold value
  exact Real.sqrt_pos.mpr (div_pos (by linarith only [hT]) (by linarith only [hT]))

theorem value_square {a : ℝ} (ha : a∈physicalDomain U) :
    (value a)^2=(radialT U a-3)/(radialT U a-1) := by
  have hT:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  exact Real.sq_sqrt (div_nonneg (by linarith only [hT]) (by linarith only [hT]))

theorem mul_value_square {a : ℝ} (ha : a∈physicalDomain U) :
    (radialT U a-1)*(value a)^2=radialT U a-3 := by
  have hL : radialT U a-1≠0 := by
    linarith only [(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1]
  rw [value_square ha]
  field_simp [hL]

theorem continuousOn_value : ContinuousOn value (physicalDomain U) := by
  apply Real.continuous_sqrt.comp_continuousOn
  apply ((continuous_radialT U).continuousOn.sub continuousOn_const).div
    ((continuous_radialT U).continuousOn.sub continuousOn_const)
  intro a ha
  change radialT U a-1 ≠ 0
  linarith only [(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1]

theorem hasDerivAt_value {a : ℝ} (ha : a∈Set.Ico 0 (maxArc U)) :
    HasDerivAt value (first a) a := by
  have hT:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1,ha.2.le⟩).2.2.1
  have hu : 0<radialT U a-3 := by linarith only [hT]
  have hL : 0<radialT U a-1 := by linarith only [hT]
  have hv:=value_pos ⟨ha.1,ha.2.le⟩
  have hd:=Energy.SupportCapacity.hasDerivAt_radialT U_pos.ne'
    (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha)
  have hr:=((hd.sub_const 3).div (hd.sub_const 1) hL.ne').sqrt
    (div_pos hu hL).ne'
  convert hr using 1 <;> try rfl
  change radialFirst U a/((radialT U a-1)^2*value a)=
    ((radialFirst U a*(radialT U a-1)-(radialT U a-3)*radialFirst U a)/
      (radialT U a-1)^2)/(2*value a)
  field_simp [hL.ne',hv.ne']
  ring

theorem hasDerivAt_first {a : ℝ} (ha : a∈Set.Ico 0 (maxArc U)) :
    HasDerivAt first (second a) a := by
  have hT:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1,ha.2.le⟩).2.2.1
  have hu : 0<radialT U a-3 := by linarith only [hT]
  have hL : 0<radialT U a-1 := by linarith only [hT]
  have hv:=value_pos ⟨ha.1,ha.2.le⟩
  have hs:=mul_value_square ⟨ha.1,ha.2.le⟩
  have hcoef : 2*radialT U a-5=2*(radialT U a-1)*(value a)^2+1 := by
    nlinarith only [hs]
  have hdT:=Energy.SupportCapacity.hasDerivAt_radialT U_pos.ne'
    (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha)
  have hdF:=Energy.SupportCapacity.hasDerivAt_radialFirst U_pos.ne'
    (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha)
  have hd:=hdF.div (((hdT.sub_const 1).pow 2).mul (hasDerivAt_value ha))
    (show (radialT U a-1)^2*value a≠0 by positivity)
  convert hd using 1 <;> try rfl
  simp only [Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  unfold first second
  rw [hcoef,←hs]
  field_simp [hL.ne',hv.ne']

theorem second_pos {a : ℝ} (ha : a∈Set.Ioo 0 (maxArc U)) : 0<second a := by
  have hratio:=actual_ratio_lower ha
  have hF:=(DiskCovering.N23.Lower.Geometry.EarCurvature.radial_interior ha).2.2
  have hpay:=mul_lt_mul_of_pos_right hratio (sq_pos_of_pos hF)
  have hnum : 0<(radialT U a-3)*(radialT U a-1)*radialSecond U a-
      (2*radialT U a-5)*(radialFirst U a)^2 := by
    rw [DiskCovering.N23.Lower.Geometry.EarCurvature.radialSecond_eq_ratio ha]
    nlinarith only [hpay]
  have hT:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1.le,ha.2.le⟩).2.2.1
  have hu : 0<radialT U a-3 := by linarith only [hT]
  have hL : 0<radialT U a-1 := by linarith only [hT]
  have hv:=value_pos ⟨ha.1.le,ha.2.le⟩
  unfold second
  exact div_pos hnum (by positivity)

theorem convexOn_value : ConvexOn ℝ (physicalDomain U) value := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f':=first) (f'':=second)
    (convex_Icc _ _) continuousOn_value
  · intro a ha
    have hi : a∈Set.Ioo 0 (maxArc U) := by
      simpa only [physicalDomain,interior_Icc] using ha
    exact (hasDerivAt_value ⟨hi.1.le,hi.2⟩).hasDerivWithinAt
  · intro a ha
    have hi : a∈Set.Ioo 0 (maxArc U) := by
      simpa only [physicalDomain,interior_Icc] using ha
    exact (hasDerivAt_first ⟨hi.1.le,hi.2⟩).hasDerivWithinAt
  · intro a ha
    apply (second_pos ?_).le
    simpa only [physicalDomain,interior_Icc] using ha

/-- The original physical target includes both endpoints. -/
theorem tangent_lower {a₀ a : ℝ} (ha₀ : a₀∈Set.Ico 0 (maxArc U))
    (ha : a∈physicalDomain U) : tangent a₀ a≤value a := by
  have hc:=convexOn_value
  have hd:=hasDerivAt_value ha₀
  have ha₀' : a₀∈physicalDomain U:=⟨ha₀.1,ha₀.2.le⟩
  unfold tangent
  by_cases hr : a₀<a
  · have hh:=hc.le_slope_of_hasDerivAt ha₀' ha hr hd
    rw [slope_def_field] at hh
    have hm:=(le_div_iff₀ (sub_pos.mpr hr)).mp hh
    linarith only [hm]
  · by_cases hl : a<a₀
    · have hh:=hc.slope_le_of_hasDerivAt ha ha₀' hl hd
      rw [slope_def_field] at hh
      have hm:=(div_le_iff₀ (sub_pos.mpr hl)).mp hh
      nlinarith only [hm]
    · have he : a=a₀:=le_antisymm (le_of_not_gt hr) (le_of_not_gt hl)
      simp only [he,sub_self,mul_zero,add_zero,le_refl]

theorem clipped_tangent_square {a₀ a : ℝ} (ha₀ : a₀∈Set.Ico 0 (maxArc U))
    (ha : a∈physicalDomain U) :
    (radialT U a-1)*(max 0 (tangent a₀ a))^2≤radialT U a-3 := by
  have hv:=value_pos ha
  have h:=max_le hv.le (tangent_lower ha₀ ha)
  have hs:=(sq_le_sq₀ (le_max_left _ _) hv.le).mpr h
  have hL : 0≤radialT U a-1 := by
    linarith only [(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1]
  have hm:=mul_le_mul_of_nonneg_left hs hL
  rwa [mul_value_square ha] at hm

theorem midpoint_lower {a b : ℝ} (ha : a∈physicalDomain U) (hb : b∈physicalDomain U) :
    value ((a+b)/2)≤(value a+value b)/2 := by
  have h:=convexOn_value.2 ha hb (by norm_num : (0 : ℝ)≤1/2)
    (by norm_num : (0 : ℝ)≤1/2) (by norm_num : (1/2 : ℝ)+1/2=1)
  simp only [smul_eq_mul] at h
  rw [show (1/2 : ℝ)*a+(1/2)*b=(a+b)/2 by ring] at h
  linarith only [h]

end
end DiskCovering.N23.Lower.Geometry.NormalizedRadialRoot
