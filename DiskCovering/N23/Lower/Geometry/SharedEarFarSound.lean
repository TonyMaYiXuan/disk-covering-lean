module

public import DiskCovering.N23.Lower.Geometry.SharedEarFarCertificate
public import DiskCovering.N23.Lower.Geometry.ShadowTangentSound
public import DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope

@[expose] public section

/-! Closed-domain concavity and certificate soundness for the first
shared-patch radius cut. The ratio bound is below two everywhere, so
the already established radial curvature gives the true global tangent. -/

namespace DiskCovering.N23.Lower.Geometry.SharedEarFarSound
open Root (U U_lt_third U_pos gapCap)

open Energy.SupportCapacity Exact.Interval DiskCovering.N23.Lower.Geometry.SharedEarFarCertificate
noncomputable section

def value (a : ℝ) : ℝ := profile (-(1/2)) 3 (radialT U a)
def first (a : ℝ) : ℝ := profileFirst (-(1/2)) 3 (radialT U a)*radialFirst U a
def second (a : ℝ) : ℝ :=
  profileSecond (-(1/2)) 3 (radialT U a)*(radialFirst U a)^2+
    profileFirst (-(1/2)) 3 (radialT U a)*radialSecond U a

private theorem ratio_lt {a : ℝ} (ha : a ∈ Set.Ioo 0 (maxArc U)) :
    profileRatio (-(1/2)) 3 (radialT U a) < radialRatio (radialT U a) (radialK U a) := by
  let T := radialT U a
  let k := radialK U a
  have hT : 3 < T := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1.le,ha.2.le⟩).2.2.1
  obtain ⟨hk0,hk1,_⟩ := DiskCovering.N23.Lower.Geometry.EarCurvature.radial_interior ha
  change 0 < k at hk0
  change k < 1 at hk1
  have hsq : 0 ≤ (k-1/2)^2*(k+1) := mul_nonneg (sq_nonneg _) (by linarith only [hk0])
  have hp : 0 ≤ 1-2*k+2*k^3 := by nlinarith only [hsq]
  have hk2 : k^2 < 1 := by
    nlinarith only [mul_pos (sub_pos.mpr hk1) (show 0 < 1+k by linarith only [hk0])]
  have hsmall : 0 < k*(2-k^2) := mul_pos hk0 (by linarith only [hk2])
  have hlarge := mul_nonneg (show 0 ≤ T by linarith only [hT]) hp
  have hrad : 2 < radialRatio T k := by
    unfold radialRatio
    apply (lt_div_iff₀ (show 0 < T*k*(1-k^2) by positivity)).mpr
    nlinarith only [hsmall,hlarge]
  have h₀ : 1/(T-(-(1/2))) ≤ 2/7 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 7/2)
      (show 7/2 ≤ T-(-(1/2)) by linarith only [hT])
    norm_num only [show (1 : ℝ)/(7/2) = 2/7 by norm_num] at h
    exact h
  have h₁ : 1/(2*(T-(-(1/2))-3)) ≤ 1 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (show 1 ≤ 2*(T-(-(1/2))-3) by linarith only [hT])
    norm_num only [div_one] at h
    exact h
  have h₂ : 1/(2*(T-(-(1/2))+3)) ≤ 1/13 := by
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 13)
      (show 13 ≤ 2*(T-(-(1/2))+3) by linarith only [hT])
  unfold profileRatio
  linarith only [h₀,h₁,h₂,hrad]

theorem hasDerivAt_value {a : ℝ} (ha : a ∈ Set.Ico 0 (maxArc U)) :
    HasDerivAt value (first a) a := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1,ha.2.le⟩).2.2.1
  exact (hasDerivAt_profile (by norm_num : (0 : ℝ) < 3)
    (show 3 < radialT U a-(-(1/2)) by linarith only [hT])).comp a
      (hasDerivAt_radialT U_pos.ne' (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha))

theorem hasDerivAt_first {a : ℝ} (ha : a ∈ Set.Ico 0 (maxArc U)) :
    HasDerivAt first (second a) a := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1,ha.2.le⟩).2.2.1
  have h₁ := (hasDerivAt_profileFirst (by norm_num : (0 : ℝ) < 3)
    (show 3 < radialT U a-(-(1/2)) by linarith only [hT])).comp a
      (hasDerivAt_radialT U_pos.ne' (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha))
  have h₂ := hasDerivAt_radialFirst U_pos.ne' (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha)
  convert h₁.mul h₂ using 1 <;>
    first | rfl | (simp only [Function.comp_apply]; unfold second; ring)

theorem second_neg {a : ℝ} (ha : a ∈ Set.Ioo 0 (maxArc U)) : second a < 0 := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1.le,ha.2.le⟩).2.2.1
  have hf := (DiskCovering.N23.Lower.Geometry.EarCurvature.radial_interior ha).2.2
  have hp := profileFirst_neg (by norm_num : (0 : ℝ) < 3)
    (show 3 < radialT U a-(-(1/2)) by linarith only [hT])
  have he : second a=profileFirst (-(1/2)) 3 (radialT U a)*
      (radialRatio (radialT U a) (radialK U a)-profileRatio (-(1/2)) 3 (radialT U a))*
        (radialFirst U a)^2 := by
    unfold second profileSecond
    rw [DiskCovering.N23.Lower.Geometry.EarCurvature.radialSecond_eq_ratio ha]
    ring
  rw [he]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hp (sub_pos.mpr (ratio_lt ha)))
    (sq_pos_of_pos hf)

theorem continuousOn_value : ContinuousOn value (physicalDomain U) := by
  have hd : ∀ a ∈ physicalDomain U,radialT U a-(-(1/2)) ≠ 0 := by
    intro a ha
    linarith only [(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1]
  exact (Real.continuous_arcsin.comp_continuousOn
    (continuousOn_const.div ((continuous_radialT U).continuousOn.sub continuousOn_const) hd)).div_const Real.pi

theorem concaveOn_value : ConcaveOn ℝ (physicalDomain U) value := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := first) (f'' := second)
    (convex_Icc _ _) continuousOn_value
  · intro a ha
    have hi : a ∈ Set.Ioo 0 (maxArc U) := by simpa only [physicalDomain,interior_Icc] using ha
    exact (hasDerivAt_value ⟨hi.1.le,hi.2⟩).hasDerivWithinAt
  · intro a ha
    have hi : a ∈ Set.Ioo 0 (maxArc U) := by simpa only [physicalDomain,interior_Icc] using ha
    exact (hasDerivAt_first ⟨hi.1.le,hi.2⟩).hasDerivWithinAt
  · intro a ha
    exact (second_neg (by simpa only [physicalDomain,interior_Icc] using ha)).le

theorem shifted_contains {d : Certificate} (h : check d=true) :
    Contains (shifted d) (radialT U d.base.anchor-(-(1/2))) := by
  have ht := (Energy.SupportCapacity.TangentCertificate.radial_contains (check_parts h).1).1
  simpa only [shifted,U,sub_neg_eq_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using!
    addBounds_contains ht (pointBounds_contains (1/2))

theorem root_contains {d : Certificate} (h : check d=true) :
    Contains d.root (profileRoot (-(1/2)) 3 (radialT U d.base.anchor)) := by
  obtain ⟨_,_,_,_,hX,hroot,_⟩ := check_parts h
  have hx := shifted_contains h
  have harg := subBounds_contains
    (nonnegativePowBounds_contains (show 0 ≤ (shifted d).lo by linarith only [hX]) hx 2)
    (pointBounds_contains 9)
  apply Exact.Interval.sqrt hroot
  have he : (3 : ℝ)^2=((9 : ℚ) : ℝ) := by norm_num
  simpa only [radicand,profileRoot,he] using harg

theorem negativeSlope_contains {d : Certificate} (h : check d=true) :
    Contains (negativeSlope d) (-first d.base.anchor) := by
  obtain ⟨hbase,_,_,_,hX,hroot,hden,_⟩ := check_parts h
  have hc := hbase
  unfold Energy.SupportCapacity.TangentCertificate.check at hc
  simp only [Bool.and_eq_true] at hc
  have hsin := Energy.SupportCapacity.TangentCertificate.checkSinPi_sound hc.1.1.2
  obtain ⟨ht,hr⟩ := Energy.SupportCapacity.TangentCertificate.radial_contains hbase
  have hx := shifted_contains h
  have hw := root_contains h
  have harg := mulBounds_contains (mulBounds_contains hr hx) hw
  have hn := scaleBounds_contains (mulBounds_contains hsin ht) 3
  have hh := mulBounds_contains hn (positiveInvBounds_contains hden harg)
  norm_num only [Rat.cast_ofNat] at hh
  have ha := Energy.SupportCapacity.TangentCertificate.anchor_mem_third hbase U_lt_third
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1,ha.2.le⟩).2.2.1
  have hrpos : 0 < radialRoot U d.base.anchor := Real.sqrt_pos.mpr (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha)
  have hwpos := profileRoot_pos (by norm_num : (0 : ℝ) < 3)
    (show 3 < radialT U d.base.anchor-(-(1/2)) by linarith only [hT])
  have hn' : Contains (negativeSlope d)
      ((Real.sin (Real.pi*(d.base.anchor : ℝ))*radialT U d.base.anchor)*3*
        (radialRoot U d.base.anchor*(radialT U d.base.anchor-(-(1/2)))*
          profileRoot (-(1/2)) 3 (radialT U d.base.anchor))⁻¹) := by
    simpa only [negativeSlope, U] using! hh
  have he : (Real.sin (Real.pi*(d.base.anchor : ℝ))*radialT U d.base.anchor)*3*
      (radialRoot U d.base.anchor*(radialT U d.base.anchor-(-(1/2)))*
        profileRoot (-(1/2)) 3 (radialT U d.base.anchor))⁻¹ = -first d.base.anchor := by
    unfold first profileFirst radialFirst
    field_simp [Real.pi_ne_zero,hrpos.ne',hwpos.ne',
      show radialT U d.base.anchor-(-(1/2)) ≠ 0 by linarith only [hT]]
  simpa only [he] using hn'

theorem value_upper {d : Certificate} (h : check d=true) : value d.base.anchor ≤ (d.value : ℝ) := by
  obtain ⟨_,hSin,hv0,hv1,hX,_,_,hvalue,_⟩ := check_parts h
  have hx := shifted_contains h
  have hs := Energy.SupportCapacity.TangentCertificate.checkSinPi_sound hSin
  have hx0 : (0 : ℝ) < (shifted d).lo := by exact_mod_cast (show 0 < (shifted d).lo by linarith only [hX])
  have hq : (3 : ℝ)/(shifted d).lo ≤ (d.sinValue.lo : ℝ) := by exact_mod_cast hvalue
  have hratio := (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) hx0 hx.1).trans (hq.trans hs.1)
  have hi := Real.arcsin_le_arcsin hratio
  have hv0R : (0 : ℝ) ≤ d.value := by exact_mod_cast hv0
  have hv1R : (d.value : ℝ) ≤ 1/2 := by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr hv1
    norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  rw [Real.arcsin_sin (by nlinarith only [hv0R,Real.pi_pos] :
    -(Real.pi/2) ≤ Real.pi*(d.value : ℝ))
    (by nlinarith only [hv1R,Real.pi_pos] : Real.pi*(d.value : ℝ) ≤ Real.pi/2)] at hi
  unfold value profile
  exact (div_le_iff₀ Real.pi_pos).mpr (by linarith only [hi])

theorem affine_bound {d : Certificate} (h : check d=true)
    {a : ℝ} (ha : a ∈ physicalDomain U) :
    value a ≤ (d.intercept : ℝ)-(d.price : ℝ)*a := by
  obtain ⟨hbase,_,_,_,_,_,_,_,hbudget⟩ := check_parts h
  have hanchor := Energy.SupportCapacity.TangentCertificate.anchor_mem_third hbase U_lt_third
  have ht := Energy.Analytic.ConcaveSupportCertificate.le_tangent concaveOn_value
    ⟨hanchor.1,hanchor.2.le⟩ ha (hasDerivAt_value hanchor)
  have hv := value_upper h
  have hd := negativeSlope_contains h
  have hrect : Contains ⟨-d.base.anchor,gapCap-d.base.anchor⟩ (a-(d.base.anchor : ℝ)) := by
    constructor
    · push_cast
      linarith only [ha.1]
    · push_cast
      linarith only [ha.2,DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap]
  have he := (mulBounds_contains (subBounds_contains (pointBounds_contains d.price) hd) hrect).2
  have hb : (d.value : ℝ)+(d.price : ℝ)*(d.base.anchor : ℝ)+
      ((slopeError d).hi : ℝ) ≤ (d.intercept : ℝ) := by exact_mod_cast hbudget
  change ((d.price : ℝ)- -first d.base.anchor)*(a-(d.base.anchor : ℝ)) ≤
    ((slopeError d).hi : ℝ) at he
  nlinarith only [ht,hv,he,hb]

end
end DiskCovering.N23.Lower.Geometry.SharedEarFarSound
