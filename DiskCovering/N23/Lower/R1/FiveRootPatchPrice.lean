module

public import DiskCovering.N23.Lower.R1.FiveRootPatchShallowCheck
public import DiskCovering.N23.Lower.R1.FiveRootPatchSeparatedCheck
public import DiskCovering.N23.Lower.Geometry.SharedEarFarSound
public import DiskCovering.N23.Lower.Geometry.SharedEarJointSound
public import DiskCovering.N23.Lower.Geometry.SharedEarPatchPair

@[expose] public section

/-! The two original shared-patch supporting planes, now valid on
the whole physical arc domain with separate far arcs. -/

namespace DiskCovering.N23.R1

open SupportCapacity
noncomputable section

namespace FiveRootPatchShallowPrice
open FiveRootPatchShallowData

theorem normal_price {a : ℝ} (ha : a ∈ physicalDomain U) :
    Geometry.SharedEarShadow.normal a+(price : ℝ)*a ≤ (normal.intercept : ℝ) := by
  have h := Geometry.ShadowTangentSound.affine_bound FiveRootPatchShallowCheck.normal_checked
    Geometry.SharedEarShadow.concaveOn_normal Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  norm_num [normal,price] at h ⊢
  linarith only [h]

theorem port_price {a : ℝ} (ha : a ∈ physicalDomain U) :
    Geometry.SharedEarShadow.port a+(price : ℝ)*a ≤ (portCeiling : ℝ) := by
  have hn := Geometry.ShadowTangentSound.affine_bound FiveRootPatchShallowCheck.portNormal_checked
    Geometry.SharedEarShadow.concaveOn_normal Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hw := Geometry.ShadowTangentSound.affine_bound FiveRootPatchShallowCheck.portWide_checked
    Geometry.SharedEarShadow.concaveOn_wide Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  norm_num [portNormal] at hn
  norm_num [portWide] at hw
  change Geometry.SharedEarShadow.normal a ≤ _ at hn
  change Geometry.SharedEarShadow.wide a ≤ _ at hw
  unfold Geometry.SharedEarShadow.port
  norm_num [price,portCeiling,portNormal,portWide]
  linarith only [hn,hw]

theorem far_eq (a : ℝ) : Geometry.SharedEarPatchPair.far (3/2) a=
    (2*Geometry.SharedEarFarSound.value a+Geometry.SharedEarShadow.normal a)/4 := by
  unfold Geometry.SharedEarPatchPair.far Geometry.SharedEarFarSound.value
    Geometry.SharedEarShadow.normal basicCapacity profile BasicKind.shift BasicKind.span
  rw [show (3/2 : ℝ)+radialT U a-1=radialT U a-(-(1/2)) by ring]
  ring

theorem far_price {a : ℝ} (ha : a ∈ physicalDomain U) :
    Geometry.SharedEarPatchPair.far (3/2) a+(price : ℝ)*a ≤ (farCeiling : ℝ) := by
  have hn := Geometry.ShadowTangentSound.affine_bound FiveRootPatchShallowCheck.farNormal_checked
    Geometry.SharedEarShadow.concaveOn_normal Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hf := Geometry.SharedEarFarSound.affine_bound FiveRootPatchShallowCheck.special_checked ha
  norm_num [farNormal] at hn
  norm_num [special] at hf
  change Geometry.SharedEarShadow.normal a ≤ _ at hn
  rw [far_eq]
  norm_num [price,farCeiling,special,farNormal]
  linarith only [hn,hf]

theorem merged_price {a : ℝ} (ha : a ∈ physicalDomain U) :
    basicCapacity .G U a/2+(price : ℝ)*a ≤ (mergedCeiling : ℝ) := by
  have h := Geometry.ShadowTangentSound.affine_bound FiveRootPatchShallowCheck.merged_checked
    (ThirdRadius.concaveOn_capacity (Or.inr (Or.inl rfl)) U_pos U_lt_third)
      Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  norm_num [merged] at h
  norm_num [price,mergedCeiling,merged]
  linarith only [h]

theorem pair_price {z b c : ℝ} (hz : z ∈ physicalDomain U)
    (hb : b ∈ physicalDomain U) (hc : c ∈ physicalDomain U) :
    Geometry.SharedEarPatchPair.capacity (3/2) z b c+(price : ℝ)*(z+b+c) ≤
      2*(farCeiling : ℝ)+(mergedCeiling : ℝ) := by
  have hz' := merged_price hz
  have hb' := far_price hb
  have hc' := far_price hc
  unfold Geometry.SharedEarPatchPair.capacity
  linarith only [hz',hb',hc']

theorem numerical_budget :
    2*(normal.intercept : ℝ)+2*(portCeiling : ℝ)+2*(farCeiling : ℝ)+
      (mergedCeiling : ℝ)-(price : ℝ)*(1-7*(gapCap : ℝ)) < 996/1000 := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr FiveRootPatchShallowCheck.budget_checked
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
  exact hcast

end FiveRootPatchShallowPrice

namespace FiveRootPatchSeparatedPrice
open FiveRootPatchSeparatedData

theorem normal_price {a : ℝ} (ha : a ∈ physicalDomain U) :
    Geometry.SharedEarShadow.normal a+(price : ℝ)*a ≤ (normal.intercept : ℝ) := by
  have h := Geometry.ShadowTangentSound.affine_bound FiveRootPatchSeparatedCheck.normal_checked
    Geometry.SharedEarShadow.concaveOn_normal Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  norm_num [normal,price] at h ⊢
  linarith only [h]

theorem port_price {a : ℝ} (ha : a ∈ physicalDomain U) :
    Geometry.SharedEarShadow.port a+(price : ℝ)*a ≤ (portCeiling : ℝ) := by
  have hn := Geometry.ShadowTangentSound.affine_bound FiveRootPatchSeparatedCheck.portNormal_checked
    Geometry.SharedEarShadow.concaveOn_normal Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hw := Geometry.ShadowTangentSound.affine_bound FiveRootPatchSeparatedCheck.portWide_checked
    Geometry.SharedEarShadow.concaveOn_wide Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  norm_num [portNormal] at hn
  norm_num [portWide] at hw
  change Geometry.SharedEarShadow.normal a ≤ _ at hn
  change Geometry.SharedEarShadow.wide a ≤ _ at hw
  unfold Geometry.SharedEarShadow.port
  norm_num [price,portCeiling,portNormal,portWide]
  linarith only [hn,hw]

theorem far_eq {z a : ℝ} (hz : z ∈ physicalDomain U) (ha : a ∈ physicalDomain U) :
    Geometry.SharedEarPatchPair.far (radialT U z-7/4) a=
      Geometry.SharedEarJoint.value (11/8) z a/2+Geometry.SharedEarShadow.normal a/4 := by
  have hT := (Geometry.EarCurvature.closed_radial hz).2.2.1
  have hV := (Geometry.EarCurvature.closed_radial ha).2.2.1
  have he : (3/2 : ℝ)/(Geometry.SharedEarJoint.mean (11/8) z a-0)=
      3/((radialT U z-7/4)+radialT U a-1) := by
    unfold Geometry.SharedEarJoint.mean Geometry.SharedEarJoint.radial
    rw [show (radialT U z-11/8+(radialT U a-11/8))/2-0 =
      ((radialT U z-7/4)+radialT U a-1)/2 by ring]
    field_simp [show (radialT U z-7/4)+radialT U a-1 ≠ 0 by linarith only [hT,hV]]
  unfold Geometry.SharedEarPatchPair.far Geometry.SharedEarJoint.value
    Geometry.SharedEarShadow.normal basicCapacity profile BasicKind.shift BasicKind.span
  rw [he]
  ring

theorem pair_price {z b c : ℝ} (hz : z ∈ physicalDomain U)
    (hb : b ∈ physicalDomain U) (hc : c ∈ physicalDomain U) :
    Geometry.SharedEarPatchPair.capacity (radialT U z-7/4) z b c+
      (price : ℝ)*(z+b+c) ≤ (pairCeiling : ℝ) := by
  have hm := Geometry.ShadowTangentSound.affine_bound FiveRootPatchSeparatedCheck.merged_checked
    (ThirdRadius.concaveOn_capacity (Or.inr (Or.inl rfl)) U_pos U_lt_third)
      Geometry.CapEndpointEnvelope.maxArc_le_gapCap hz
  have hb' := Geometry.ShadowTangentSound.affine_bound FiveRootPatchSeparatedCheck.farNormal_checked
    Geometry.SharedEarShadow.concaveOn_normal Geometry.CapEndpointEnvelope.maxArc_le_gapCap hb
  have hc' := Geometry.ShadowTangentSound.affine_bound FiveRootPatchSeparatedCheck.farNormal_checked
    Geometry.SharedEarShadow.concaveOn_normal Geometry.CapEndpointEnvelope.maxArc_le_gapCap hc
  have hjb := Geometry.SharedEarJointSound.affine_bound FiveRootPatchSeparatedCheck.special_checked hz hb
  have hjc := Geometry.SharedEarJointSound.affine_bound FiveRootPatchSeparatedCheck.special_checked hz hc
  norm_num [merged] at hm
  norm_num [farNormal] at hb' hc'
  norm_num [special] at hjb hjc
  change Geometry.SharedEarShadow.normal b ≤ _ at hb'
  change Geometry.SharedEarShadow.normal c ≤ _ at hc'
  unfold Geometry.SharedEarPatchPair.capacity
  rw [far_eq hz hb,far_eq hz hc]
  norm_num [pairCeiling,price,merged,special,farNormal]
  linarith only [hm,hb',hc',hjb,hjc]

theorem numerical_budget :
    2*(normal.intercept : ℝ)+2*(portCeiling : ℝ)+(pairCeiling : ℝ)-
      (price : ℝ)*(1-7*(gapCap : ℝ)) < 995/1000 := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr FiveRootPatchSeparatedCheck.budget_checked
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
  exact hcast

end FiveRootPatchSeparatedPrice
end
end DiskCovering.N23.R1
