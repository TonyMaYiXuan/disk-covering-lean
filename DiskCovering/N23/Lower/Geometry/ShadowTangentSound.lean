module

public import DiskCovering.N23.Lower.Geometry.SharedEarShadowConcavity
public import DiskCovering.Energy.SupportCapacity.SupportCapacityThirdTangent

@[expose] public section

/-! The unchanged exact tangent checker at the fixed N23 radius.
Concavity is supplied by a proved analytic theorem for the profile in
question. The finite point and derivative enclosures retain their
original rational meaning. -/

namespace DiskCovering.N23.Lower.Geometry.ShadowTangentSound
open Root (U U_lt_third U_pos upperRadiusQ)

open Energy.SupportCapacity Energy.SupportCapacity.TangentCertificate Exact.Interval
noncomputable section

theorem negativeSlope_contains {A : ℚ} {d : Certificate}
    (h : check upperRadiusQ A d = true) :
    Contains (negativeSlope upperRadiusQ d) (-basicFirst d.kind U d.anchor) := by
  obtain ⟨_,_,_,_,_,_,_,_,hX,_,hden,_⟩ := check_facts h
  have hc := h
  unfold check at hc
  simp only [Bool.and_eq_true] at hc
  have hs := checkSinPi_sound hc.1.1.2
  obtain ⟨ht,hv⟩ := radial_contains h
  have hx := shifted_contains h
  have hw := profile_contains h
  have hd := mulBounds_contains (mulBounds_contains hv hx) hw
  have hn := mulBounds_contains (scaleBounds_contains hs (d.kind.span : ℚ)) ht
  have hh := mulBounds_contains hn (positiveInvBounds_contains hden hd)
  have ha := anchor_mem_third h U_lt_third
  have hcR : (0 : ℝ) < d.kind.span := d.kind.parameters.1
  have hXR : (d.kind.span : ℝ) < radialT U d.anchor-(d.kind.shift : ℝ) :=
    (show (d.kind.span : ℝ) < ((shifted upperRadiusQ d).lo : ℝ) by
      exact_mod_cast hX).trans_le hx.1
  have hvp : 0 < radialRoot U d.anchor :=
    Real.sqrt_pos.mpr (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha)
  have hwp := profileRoot_pos hcR hXR
  simp only [Rat.cast_natCast] at hh
  change Contains (negativeSlope upperRadiusQ d)
    ((Real.sin (Real.pi*(d.anchor : ℝ))*(d.kind.span : ℝ)*radialT U d.anchor)*
      (radialRoot U d.anchor*(radialT U d.anchor-(d.kind.shift : ℝ))*
        profileRoot d.kind.shift d.kind.span (radialT U d.anchor))⁻¹) at hh
  have he : (Real.sin (Real.pi*(d.anchor : ℝ))*(d.kind.span : ℝ)*radialT U d.anchor)*
      (radialRoot U d.anchor*(radialT U d.anchor-(d.kind.shift : ℝ))*
        profileRoot d.kind.shift d.kind.span (radialT U d.anchor))⁻¹ =
      -basicFirst d.kind U d.anchor := by
    unfold basicFirst profileFirst radialFirst
    field_simp [Real.pi_ne_zero,hvp.ne',hwp.ne',(hcR.trans hXR).ne']
  simpa only [he] using hh

theorem affine_bound {A : ℚ} {d : Certificate}
    (h : check upperRadiusQ A d = true)
    (hc : ConcaveOn ℝ (physicalDomain U) (basicCapacity d.kind U))
    (hArc : maxArc U ≤ (A : ℝ)) {a : ℝ} (ha : a ∈ physicalDomain U) :
    basicCapacity d.kind U a ≤ (d.intercept : ℝ)-(d.price : ℝ)*a := by
  obtain ⟨_,_,_,_,_,_,_,_,hX,_,_,_,hP,_,_⟩ := check_facts h
  have hat := anchor_mem_third h U_lt_third
  have hx := shifted_contains h
  have hcR : (0 : ℝ) < d.kind.span := d.kind.parameters.1
  have hXR : (d.kind.span : ℝ) < radialT U d.anchor-(d.kind.shift : ℝ) :=
    (show (d.kind.span : ℝ) < ((shifted upperRadiusQ d).lo : ℝ) by
      exact_mod_cast hX).trans_le hx.1
  have hderiv : HasDerivAt (basicCapacity d.kind U)
      (basicFirst d.kind U d.anchor) d.anchor :=
    (hasDerivAt_profile hcR hXR).comp (d.anchor : ℝ)
      (hasDerivAt_radialT U_pos.ne' (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos hat))
  have htan := Energy.Analytic.ConcaveSupportCertificate.le_tangent hc
    ⟨hat.1,hat.2.le⟩ ha hderiv
  have hv := value_upper_checked h
  change basicCapacity d.kind U d.anchor ≤ (d.value : ℝ) at hv
  have hd := negativeSlope_contains h
  have he := subBounds_contains (pointBounds_contains d.price) hd
  have hrect : Contains ⟨-d.anchor,A-d.anchor⟩ (a-(d.anchor : ℝ)) := by
    constructor
    · push_cast
      linarith only [ha.1]
    · push_cast
      linarith only [ha.2,hArc]
  have hm := (mulBounds_contains he hrect).2
  have hPr : (d.value : ℝ)+(d.price : ℝ)*(d.anchor : ℝ)+
      ((slopeError upperRadiusQ A d).hi : ℝ) ≤ (d.intercept : ℝ) := by
    exact_mod_cast hP
  change ((d.price : ℝ)- -basicFirst d.kind U d.anchor)*(a-(d.anchor : ℝ)) ≤
    ((slopeError upperRadiusQ A d).hi : ℝ) at hm
  nlinarith only [htan,hv,hm,hPr]

end
end DiskCovering.N23.Lower.Geometry.ShadowTangentSound
