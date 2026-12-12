module

public import DiskCovering.N23.Lower.Geometry.EarCurvature

@[expose] public section

/-! The square root of the ACTUAL radial increment T(a)-3 is convex
on the complete physical arc interval. Its second derivative has an
explicit positive remainder following from T^2+2Tk>15. This retains the
large radial curvature near the physical arc endpoint; no decimal fit,
radial mesh, derivative gate or joint-capacity concavity is assumed. -/
namespace DiskCovering.N23.Lower.Geometry.RadialIncrementRoot
open Root (U U_pos upperRadiusQ)
open Energy.SupportCapacity
noncomputable section

def value (a : ℝ) : ℝ:=Real.sqrt (radialT U a-3)
def first (a : ℝ) : ℝ:=radialFirst U a/(2*value a)
def second (a : ℝ) : ℝ:=
  (2*(radialT U a-3)*radialSecond U a-(radialFirst U a)^2)/(4*(value a)^3)

def curvatureNumerator (T k : ℝ) : ℝ:=
  2*(T-3)*(T+2*k-k^3)-T*k*(1-k^2)

/-- The original radial equation supplies the first strictly positive
term. The remaining terms are nonnegative for T>=3 and 0<=k<=1. -/
theorem curvature_identity (T k : ℝ) :
    curvatureNumerator T k=
      (T^2+2*T*k-15)+(T-3)^2+
        (T-3)*(1-k)*k*(1+k)+3*(1-k)^2*(2+k) := by
  unfold curvatureNumerator
  ring

theorem curvature_numerator_pos {T k : ℝ} (hT : 3≤T)
    (hk0 : 0≤k) (hk1 : k≤1) (hmass : 15<T^2+2*T*k) :
    0<curvatureNumerator T k := by
  have hrest : 0≤(T-3)^2+(T-3)*(1-k)*k*(1+k)+3*(1-k)^2*(2+k) := by
    have hu : 0≤T-3:=by linarith only [hT]
    have hv : 0≤1-k:=sub_nonneg.mpr hk1
    positivity
  rw [curvature_identity]
  linarith only [hrest,hmass]

theorem ratio_lower {T k : ℝ} (hT : 3≤T)
    (hk0 : 0<k) (hk1 : k<1) (hmass : 15<T^2+2*T*k) :
    (1 : ℝ)<2*(T-3)*radialRatio T k := by
  have hT0 : 0<T:=by linarith only [hT]
  have hk2 : 0<1-k^2 := by
    have h:=mul_pos (sub_pos.mpr hk1) (show 0<1+k by linarith only [hk0])
    nlinarith only [h]
  have hn:=curvature_numerator_pos hT hk0.le hk1.le hmass
  have hden : 0<T*k*(1-k^2):=by positivity
  unfold radialRatio
  rw [←mul_div_assoc]
  apply (lt_div_iff₀ hden).mpr
  unfold curvatureNumerator at hn
  nlinarith only [hn]

theorem actual_ratio_lower {a : ℝ} (ha : a∈Set.Ioo 0 (maxArc U)) :
    (1 : ℝ)<2*(radialT U a-3)*radialRatio (radialT U a) (radialK U a) := by
  obtain ⟨_,_,hT,_,_,hrel⟩:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1.le,ha.2.le⟩
  obtain ⟨hk0,hk1,_⟩:=DiskCovering.N23.Lower.Geometry.EarCurvature.radial_interior ha
  have hmass : 15<(radialT U a)^2+2*radialT U a*radialK U a := by
    rw [←hrel]
    norm_num [DiskCovering.N23.Lower.Geometry.EarCurvatureData.massQ,upperRadiusQ]
  exact ratio_lower hT.le hk0 hk1 hmass

theorem value_pos {a : ℝ} (ha : a∈physicalDomain U) : 0<value a := by
  unfold value
  exact Real.sqrt_pos.mpr (by linarith only [(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1])

theorem value_square {a : ℝ} (ha : a∈physicalDomain U) :
    (value a)^2=radialT U a-3 := by
  exact Real.sq_sqrt (by linarith only [(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1])

theorem continuous_value : Continuous value := by
  exact ((continuous_radialT U).sub continuous_const).sqrt

theorem hasDerivAt_value {a : ℝ} (ha : a∈Set.Ico 0 (maxArc U)) :
    HasDerivAt value (first a) a := by
  have hT:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1,ha.2.le⟩).2.2.1
  have hd:=(Energy.SupportCapacity.hasDerivAt_radialT U_pos.ne'
    (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha)).sub_const 3
  exact hd.sqrt (by linarith only [hT])

theorem hasDerivAt_first {a : ℝ} (ha : a∈Set.Ico 0 (maxArc U)) :
    HasDerivAt first (second a) a := by
  have hv:=value_pos ⟨ha.1,ha.2.le⟩
  have hs:=value_square ⟨ha.1,ha.2.le⟩
  have hF:=Energy.SupportCapacity.hasDerivAt_radialFirst U_pos.ne'
    (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha)
  have hd:=hF.div ((hasDerivAt_value ha).const_mul 2)
    (show 2*value a≠0 by positivity)
  convert hd using 1 <;> try rfl
  unfold first second
  rw [←hs]
  field_simp [hv.ne']
  ring

theorem second_pos {a : ℝ} (ha : a∈Set.Ioo 0 (maxArc U)) : 0<second a := by
  have hratio:=actual_ratio_lower ha
  have hF:=(DiskCovering.N23.Lower.Geometry.EarCurvature.radial_interior ha).2.2
  have hpay:=mul_lt_mul_of_pos_right hratio (sq_pos_of_pos hF)
  have hR:=DiskCovering.N23.Lower.Geometry.EarCurvature.radialSecond_eq_ratio ha
  have hnum : 0<2*(radialT U a-3)*radialSecond U a-(radialFirst U a)^2 := by
    rw [hR]
    nlinarith only [hpay]
  have hv:=value_pos ⟨ha.1.le,ha.2.le⟩
  unfold second
  exact div_pos hnum (by positivity)

theorem convexOn_value : ConvexOn ℝ (physicalDomain U) value := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f':=first) (f'':=second)
    (convex_Icc _ _) continuous_value.continuousOn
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

/-- A genuine global lower support at any interior-left physical
anchor; the target may be the square-root endpoint maxArc(U). -/
theorem tangent_lower {a₀ a : ℝ} (ha₀ : a₀∈Set.Ico 0 (maxArc U))
    (ha : a∈physicalDomain U) :
    value a₀+first a₀*(a-a₀)≤value a := by
  have hc:=convexOn_value
  have hd:=hasDerivAt_value ha₀
  have ha₀' : a₀∈physicalDomain U:=⟨ha₀.1,ha₀.2.le⟩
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

/-- Two original arcs may be averaged after convexity is proved.
This does not replace either physical support or change its identity. -/
theorem midpoint_lower {a b : ℝ} (ha : a∈physicalDomain U) (hb : b∈physicalDomain U) :
    value ((a+b)/2)≤(value a+value b)/2 := by
  have h:=convexOn_value.2 ha hb (by norm_num : (0 : ℝ)≤1/2)
    (by norm_num : (0 : ℝ)≤1/2) (by norm_num : (1/2 : ℝ)+1/2=1)
  simp only [smul_eq_mul] at h
  rw [show (1/2 : ℝ)*a+(1/2)*b=(a+b)/2 by ring] at h
  linarith only [h]

end
end DiskCovering.N23.Lower.Geometry.RadialIncrementRoot
