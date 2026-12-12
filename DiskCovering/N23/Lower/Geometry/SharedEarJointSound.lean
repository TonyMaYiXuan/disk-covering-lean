module

public import DiskCovering.N23.Lower.Geometry.SharedEarJointCertificate
public import DiskCovering.N23.Lower.Geometry.SharedEarJoint
public import DiskCovering.N23.Lower.Geometry.ShadowTangentSound
public import DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope

@[expose] public section

/-! Soundness of the fixed two-arc certificate. The true joint
concavity theorem extends the checked point and both checked partial
derivatives to the entire closed physical arc square. -/

namespace DiskCovering.N23.Lower.Geometry.SharedEarJointSound
open Root (U U_lt_third gapCap upperRadiusQ)

open Energy.SupportCapacity Exact.Interval DiskCovering.N23.Lower.Geometry.SharedEarJointCertificate
noncomputable section

theorem mean_contains {d : Certificate} (h : check d=true) :
    Contains (mean d) (DiskCovering.N23.Lower.Geometry.SharedEarJoint.mean d.shift d.left.anchor d.right.anchor) := by
  have hp := check_parts h
  have hL := (Energy.SupportCapacity.TangentCertificate.radial_contains hp.1).1
  have hR := (Energy.SupportCapacity.TangentCertificate.radial_contains hp.2.1).1
  have hm := subBounds_contains
    (scaleBounds_contains (addBounds_contains hL hR) (1/2)) (pointBounds_contains d.shift)
  have he : (radialT U d.left.anchor+radialT U d.right.anchor)*
      (((1/2 : ℚ) : ℝ))-(d.shift : ℝ)=
      DiskCovering.N23.Lower.Geometry.SharedEarJoint.mean d.shift d.left.anchor d.right.anchor := by
    dsimp only [DiskCovering.N23.Lower.Geometry.SharedEarJoint.mean,DiskCovering.N23.Lower.Geometry.SharedEarJoint.radial]
    norm_num
    ring
  change Contains (mean d) ((radialT U d.left.anchor+radialT U d.right.anchor)*
    (((1/2 : ℚ) : ℝ))-(d.shift : ℝ)) at hm
  rwa [he] at hm

theorem root_contains {d : Certificate} (h : check d=true) :
    Contains d.root (profileRoot 0 (3/2)
      (DiskCovering.N23.Lower.Geometry.SharedEarJoint.mean d.shift d.left.anchor d.right.anchor)) := by
  have hf := (check_parts h).2.2.2
  have hm := mean_contains h
  have hm0 : 0 ≤ (mean d).lo := by linarith only [hf.2.2.2.2.2.1]
  have ha := subBounds_contains (nonnegativePowBounds_contains hm0 hm 2)
    (pointBounds_contains (9/4))
  apply Exact.Interval.sqrt hf.2.2.2.2.2.2.1
  have he : (DiskCovering.N23.Lower.Geometry.SharedEarJoint.mean d.shift d.left.anchor d.right.anchor-0)^2-(3/2)^2=
      (DiskCovering.N23.Lower.Geometry.SharedEarJoint.mean d.shift d.left.anchor d.right.anchor)^2-
        (((9/4 : ℚ) : ℝ)) := by norm_num
  simpa only [radicand,profileRoot,he] using ha

theorem partial_contains {d : Certificate} (h : check d=true)
    (side : Energy.SupportCapacity.TangentCertificate.Certificate)
    (hs : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap side=true)
    (hden : 0 < (denominator d side).lo) :
    Contains (negativeSlope d side)
      (-(profileFirst 0 (3/2)
        (DiskCovering.N23.Lower.Geometry.SharedEarJoint.mean d.shift d.left.anchor d.right.anchor)*
        radialFirst U side.anchor/2)) := by
  have hc := hs
  unfold Energy.SupportCapacity.TangentCertificate.check at hc
  simp only [Bool.and_eq_true] at hc
  have hsin := Energy.SupportCapacity.TangentCertificate.checkSinPi_sound hc.1.1.2
  obtain ⟨hT,hroot⟩ := Energy.SupportCapacity.TangentCertificate.radial_contains hs
  have hm := mean_contains h
  have hJ := root_contains h
  have hprod := mulBounds_contains (mulBounds_contains hroot hm) hJ
  have hnum := scaleBounds_contains (mulBounds_contains hsin hT) (3/4)
  have hh := mulBounds_contains hnum (positiveInvBounds_contains hden hprod)
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at hh
  have hf := (check_parts h).2.2.2
  have hshift : (d.shift : ℝ) ≤ 3/2 := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr hf.1
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hcast
    exact hcast
  have hLa := Energy.SupportCapacity.TangentCertificate.anchor_mem_third (check_parts h).1 U_lt_third
  have hRa := Energy.SupportCapacity.TangentCertificate.anchor_mem_third (check_parts h).2.1 U_lt_third
  have hmean := DiskCovering.N23.Lower.Geometry.SharedEarJoint.mean_gt hshift ⟨hLa.1,hLa.2.le⟩ ⟨hRa.1,hRa.2.le⟩
  have ha := Energy.SupportCapacity.TangentCertificate.anchor_mem_third hs U_lt_third
  have hrootPos : 0 < radialRoot U side.anchor :=
    Real.sqrt_pos.mpr (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha)
  have hJpos := profileRoot_pos (j := 0)
    (by norm_num : (0 : ℝ) < 3/2) (by rwa [sub_zero])
  change Contains (negativeSlope d side)
    ((Real.sin (Real.pi*(side.anchor : ℝ))*radialT U side.anchor)*(3/4)*
      (radialRoot U side.anchor*
        DiskCovering.N23.Lower.Geometry.SharedEarJoint.mean d.shift d.left.anchor d.right.anchor*
        profileRoot 0 (3/2) (DiskCovering.N23.Lower.Geometry.SharedEarJoint.mean d.shift d.left.anchor d.right.anchor))⁻¹) at hh
  have he : (Real.sin (Real.pi*(side.anchor : ℝ))*radialT U side.anchor)*(3/4)*
      (radialRoot U side.anchor*
        DiskCovering.N23.Lower.Geometry.SharedEarJoint.mean d.shift d.left.anchor d.right.anchor*
        profileRoot 0 (3/2) (DiskCovering.N23.Lower.Geometry.SharedEarJoint.mean d.shift d.left.anchor d.right.anchor))⁻¹ =
      -(profileFirst 0 (3/2) (DiskCovering.N23.Lower.Geometry.SharedEarJoint.mean d.shift d.left.anchor d.right.anchor)*
        radialFirst U side.anchor/2) := by
    unfold profileFirst radialFirst
    norm_num only [sub_zero]
    field_simp [Real.pi_ne_zero,hrootPos.ne',hJpos.ne',
      show DiskCovering.N23.Lower.Geometry.SharedEarJoint.mean d.shift d.left.anchor d.right.anchor ≠ 0 by
        linarith only [hmean]]
    ring
  simpa only [he] using hh

theorem value_upper {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.SharedEarJoint.value d.shift d.left.anchor d.right.anchor ≤ (d.value : ℝ) := by
  obtain ⟨hL,hR,hSin,hshift,hLa,hRa,hv0,hv1,hm,hroot,hdenL,hdenR,hvalue,hbudget⟩ :=
    check_parts h
  have hmean := mean_contains h
  have hs := Energy.SupportCapacity.TangentCertificate.checkSinPi_sound hSin
  have hmean0 : (0 : ℝ) < (mean d).lo := by exact_mod_cast (show 0 < (mean d).lo by linarith only [hm])
  have hq : (3/2 : ℝ)/(mean d).lo ≤ (d.sinValue.lo : ℝ) := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr hvalue
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hcast
    exact hcast
  have hb := (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3/2)
    hmean0 hmean.1).trans (hq.trans hs.1)
  have hi := Real.arcsin_le_arcsin hb
  have hv0R : (0 : ℝ) ≤ d.value := by exact_mod_cast hv0
  have hv1R : (d.value : ℝ) ≤ 1/2 := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr hv1
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hcast
    exact hcast
  rw [Real.arcsin_sin (by nlinarith only [hv0R,Real.pi_pos] :
    -(Real.pi/2) ≤ Real.pi*(d.value : ℝ))
    (by nlinarith only [hv1R,Real.pi_pos] : Real.pi*(d.value : ℝ) ≤ Real.pi/2)] at hi
  unfold DiskCovering.N23.Lower.Geometry.SharedEarJoint.value profile
  simp only [sub_zero]
  exact (div_le_iff₀ Real.pi_pos).mpr (by linarith only [hi])

private theorem displacement {anchor a : ℝ} {q : ℚ}
    (he : anchor=(q : ℝ)) (ha : a ∈ physicalDomain U) :
    Contains ⟨-q,gapCap-q⟩ (a-anchor) := by
  rw [he]
  constructor
  · push_cast
    linarith only [ha.1]
  · push_cast
    linarith only [ha.2,DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap]

theorem affine_bound {d : Certificate} (h : check d=true)
    {a b : ℝ} (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarJoint.value d.shift a b ≤
      (d.intercept : ℝ)-(d.priceLeft : ℝ)*a-(d.priceRight : ℝ)*b := by
  obtain ⟨hL,hR,hSin,hshift,hLa,hRa,hv0,hv1,hm,hroot,hdenL,hdenR,hvalue,hbudget⟩ :=
    check_parts h
  have hLt := Energy.SupportCapacity.TangentCertificate.anchor_mem_third hL U_lt_third
  have hRt := Energy.SupportCapacity.TangentCertificate.anchor_mem_third hR U_lt_third
  have hshiftR : (d.shift : ℝ) ≤ 3/2 := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr hshift
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at hcast
    exact hcast
  have htan := DiskCovering.N23.Lower.Geometry.SharedEarJoint.le_tangent hshiftR
    ⟨by exact_mod_cast hLa,hLt.2⟩ ⟨by exact_mod_cast hRa,hRt.2⟩ ha hb
  have hv := value_upper h
  have hdx := partial_contains h d.left hL hdenL
  have hdy := partial_contains h d.right hR hdenR
  have hleft := (mulBounds_contains
    (subBounds_contains (pointBounds_contains d.priceLeft) hdx)
    (displacement (q := d.left.anchor) rfl ha)).2
  have hright := (mulBounds_contains
    (subBounds_contains (pointBounds_contains d.priceRight) hdy)
    (displacement (q := d.right.anchor) rfl hb)).2
  have hbudgetR : (d.value : ℝ)+(d.priceLeft : ℝ)*(d.left.anchor : ℝ)+
      (d.priceRight : ℝ)*(d.right.anchor : ℝ)+
      ((slopeError d d.left d.priceLeft).hi : ℝ)+
      ((slopeError d d.right d.priceRight).hi : ℝ) ≤ (d.intercept : ℝ) := by
    exact_mod_cast hbudget
  change ((d.priceLeft : ℝ)- -DiskCovering.N23.Lower.Geometry.SharedEarJoint.firstLeft
    d.shift d.left.anchor d.right.anchor)*(a-(d.left.anchor : ℝ)) ≤
      ((slopeError d d.left d.priceLeft).hi : ℝ) at hleft
  change ((d.priceRight : ℝ)- -DiskCovering.N23.Lower.Geometry.SharedEarJoint.firstRight
    d.shift d.left.anchor d.right.anchor)*(b-(d.right.anchor : ℝ)) ≤
      ((slopeError d d.right d.priceRight).hi : ℝ) at hright
  nlinarith only [htan,hv,hleft,hright,hbudgetR]

end
end DiskCovering.N23.Lower.Geometry.SharedEarJointSound
