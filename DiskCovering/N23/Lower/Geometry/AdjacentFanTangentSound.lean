module

public import DiskCovering.N23.Lower.Geometry.AdjacentFanTangentSource
public import DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope
public import DiskCovering.N23.Lower.Geometry.ShadowTangentSound
public import DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope

@[expose] public section

/-! Exact checked values and derivatives extend to the whole physical
arc domain by Ω concavity and T convexity. No arc sampling is used. -/
namespace DiskCovering.N23.Lower.Geometry.AdjacentFanTangent
open Root (U U_lt_third gapCap)
open Energy.SupportCapacity Exact.Interval
noncomputable section

theorem radial_contains {d : Certificate} (h : check d=true) :
    Contains (radial d) (radialT U d.base.anchor) ∧
      Contains d.base.root (radialRoot U d.base.anchor) :=
  Energy.SupportCapacity.TangentCertificate.radial_contains (base_checked h)

theorem argument_contains {d : Certificate} (h : check d=true) :
    Contains (argument d) ((radialT U d.base.anchor-1)/8) := by
  have ht:=scaleBounds_contains
    (subBounds_contains (radial_contains h).1 (pointBounds_contains 1)) (1/8)
  simpa only [argument,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,mul_one_div] using ht

theorem root_contains {d : Certificate} (h : check d=true) :
    Contains d.root (Real.sqrt (1-((radialT U d.base.anchor-1)/8)^2)) := by
  obtain ⟨_,_,_,_,harg,_,hr,_,_,_⟩:=check_facts h
  have ht:=Exact.Interval.sqrt hr
    (subBounds_contains (pointBounds_contains 1)
      (nonnegativePowBounds_contains harg (argument_contains h) 2))
  simpa only [radicand,Rat.cast_one] using ht

theorem value_upper {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope.value d.base.anchor≤(d.value : ℝ) := by
  obtain ⟨_,_,h0,h1,_,hcos,_,_,_,_⟩:=check_facts h
  have hc:=h
  unfold check at hc
  simp only [Bool.and_eq_true] at hc
  have htrig:=Energy.SupportCapacity.TangentCertificate.checkCosPi_sound hc.1.2
  have hcosR : (d.cosValue.hi : ℝ)≤((argument d).lo : ℝ) := by exact_mod_cast hcos
  have ha0 : (0 : ℝ)≤d.value := by exact_mod_cast h0
  have ha1 : (d.value : ℝ)≤1 := by exact_mod_cast h1
  have hm:=Real.arccos_le_arccos (htrig.2.trans (hcosR.trans (argument_contains h).1))
  rw [Real.arccos_cos (by positivity) (by nlinarith only [ha1,Real.pi_pos])] at hm
  exact (div_le_iff₀ Real.pi_pos).mpr (by nlinarith only [hm])

theorem negativeSlope_contains {d : Certificate} (h : check d=true) :
    Contains (negativeSlope d)
      (-((d.weight : ℝ)*DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope.first d.base.anchor-
        (d.radialWeight : ℝ)*radialFirst U d.base.anchor)) := by
  obtain ⟨_,_,_,_,_,_,_,hroot,hbase,_⟩:=check_facts h
  have hb:=base_checked h
  have ht:=hb
  unfold Energy.SupportCapacity.TangentCertificate.check at ht
  simp only [Bool.and_eq_true] at ht
  have hs:=Energy.SupportCapacity.TangentCertificate.checkSinPi_sound ht.1.1.2
  have htT:=(radial_contains h).1
  have htR:=(radial_contains h).2
  have hv:=root_contains h
  have hr0 : 0<radialRoot U d.base.anchor :=
    (show (0 : ℝ)<d.base.root.lo by exact_mod_cast hbase).trans_le htR.1
  have hv0 : 0<Real.sqrt (1-((radialT U d.base.anchor-1)/8)^2) :=
    (show (0 : ℝ)<d.root.lo by exact_mod_cast hroot).trans_le hv.1
  have hf:=mulBounds_contains (mulBounds_contains hs htT)
    (positiveInvBounds_contains hbase htR)
  have hg:=addBounds_contains
    (scaleBounds_contains (positiveInvBounds_contains hroot hv) (d.weight/8))
    (scaleBounds_contains Exact.Interval.ScalarTrigInterval.pi_contains d.radialWeight)
  have hh:=mulBounds_contains hf hg
  simp only [Rat.cast_div,Rat.cast_ofNat] at hh
  change Contains (negativeSlope d)
    ((Real.sin (Real.pi*(d.base.anchor : ℝ))*radialT U d.base.anchor)*
      (radialRoot U d.base.anchor)⁻¹*
      ((Real.sqrt (1-((radialT U d.base.anchor-1)/8)^2))⁻¹*((d.weight : ℝ)/8)+
        Real.pi*(d.radialWeight : ℝ))) at hh
  convert hh using 1
  unfold DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope.first radialFirst
  field_simp [Real.pi_ne_zero,hr0.ne',hv0.ne']
  ring

theorem affine_bound {d : Certificate} (h : check d=true)
    {a : ℝ} (ha : a∈physicalDomain U) :
    (d.weight : ℝ)*DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope.value a-
      (d.radialWeight : ℝ)*(radialT U a-1)+(d.price : ℝ)*a≤(d.intercept : ℝ) := by
  obtain ⟨hg,hl,_,_,_,_,_,_,_,hgate⟩:=check_facts h
  have hgR : (0 : ℝ)≤d.weight := by exact_mod_cast hg
  have hlR : (0 : ℝ)≤d.radialWeight := by exact_mod_cast hl
  have hat:=Energy.SupportCapacity.TangentCertificate.anchor_mem_third (base_checked h) U_lt_third
  have hΩ:=mul_le_mul_of_nonneg_left (DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope.le_tangent hat ha) hgR
  have hT:=mul_le_mul_of_nonneg_left (DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope.radial_lower_tangent hat ha) hlR
  have hv:=mul_le_mul_of_nonneg_left (value_upper h) hgR
  have ht:=mul_le_mul_of_nonneg_left (radial_contains h).1.1 hlR
  have hs:=subBounds_contains (pointBounds_contains d.price) (negativeSlope_contains h)
  have hr : Contains ⟨-d.base.anchor,gapCap-d.base.anchor⟩ (a-(d.base.anchor : ℝ)) := by
    constructor
    · push_cast
      linarith only [ha.1]
    · push_cast
      linarith only [ha.2,DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap]
  have hm:=(mulBounds_contains hs hr).2
  have hgateR : (d.weight : ℝ)*(d.value : ℝ)-
      (d.radialWeight : ℝ)*(((radial d).lo : ℝ)-1)+
      (d.price : ℝ)*(d.base.anchor : ℝ)+((error d).hi : ℝ)≤(d.intercept : ℝ) := by
    exact_mod_cast hgate
  change ((d.price : ℝ)- -((d.weight : ℝ)*DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope.first d.base.anchor-
      (d.radialWeight : ℝ)*radialFirst U d.base.anchor))*(a-(d.base.anchor : ℝ))≤
      ((error d).hi : ℝ) at hm
  nlinarith only [hΩ,hT,hv,ht,hm,hgateR]

end
end DiskCovering.N23.Lower.Geometry.AdjacentFanTangent
