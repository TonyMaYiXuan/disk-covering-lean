module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPatchShallowCheck
public import DiskCovering.N23.Lower.Residual.R1.FiveRootPatchSeparatedCheck
public import DiskCovering.N23.Lower.Geometry.SharedEarFarSound
public import DiskCovering.N23.Lower.Geometry.SharedEarJointSound
public import DiskCovering.N23.Lower.Geometry.SharedEarPatchPair

@[expose] public section

/-! The two original shared-patch supporting planes, now valid on
the whole physical arc domain with separate far arcs. -/

namespace DiskCovering.N23.Lower.Residual.R1
open Root (U U_lt_third U_pos gapCap)

open Energy.SupportCapacity
noncomputable section

namespace FiveRootPatchShallowPrice
open DiskCovering.N23.Lower.Residual.R1.FiveRootPatchShallowData

theorem normal_price {a : ℝ} (ha : a ∈ physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal a+(price : ℝ)*a ≤ (normal.intercept : ℝ) := by
  have h := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound DiskCovering.N23.Lower.Residual.R1.FiveRootPatchShallowCheck.normal_checked
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  norm_num [normal,price] at h ⊢
  linarith only [h]

theorem port_price {a : ℝ} (ha : a ∈ physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a+(price : ℝ)*a ≤ (portCeiling : ℝ) := by
  have hn := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound DiskCovering.N23.Lower.Residual.R1.FiveRootPatchShallowCheck.portNormal_checked
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hw := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound DiskCovering.N23.Lower.Residual.R1.FiveRootPatchShallowCheck.portWide_checked
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.concaveOn_wide DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  norm_num [portNormal] at hn
  norm_num [portWide] at hw
  change DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal a ≤ _ at hn
  change DiskCovering.N23.Lower.Geometry.SharedEarShadow.wide a ≤ _ at hw
  unfold DiskCovering.N23.Lower.Geometry.SharedEarShadow.port
  norm_num [price,portCeiling,portNormal,portWide]
  linarith only [hn,hw]

theorem far_eq (a : ℝ) : DiskCovering.N23.Lower.Geometry.SharedEarPatchPair.far (3/2) a=
    (2*DiskCovering.N23.Lower.Geometry.SharedEarFarSound.value a+DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal a)/4 := by
  unfold DiskCovering.N23.Lower.Geometry.SharedEarPatchPair.far DiskCovering.N23.Lower.Geometry.SharedEarFarSound.value
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal basicCapacity profile Energy.SupportCapacity.BasicKind.shift Energy.SupportCapacity.BasicKind.span
  rw [show (3/2 : ℝ)+radialT U a-1=radialT U a-(-(1/2)) by ring]
  ring_nf

theorem far_price {a : ℝ} (ha : a ∈ physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarPatchPair.far (3/2) a+(price : ℝ)*a ≤ (farCeiling : ℝ) := by
  have hn := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound DiskCovering.N23.Lower.Residual.R1.FiveRootPatchShallowCheck.farNormal_checked
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hf := DiskCovering.N23.Lower.Geometry.SharedEarFarSound.affine_bound DiskCovering.N23.Lower.Residual.R1.FiveRootPatchShallowCheck.special_checked ha
  norm_num [farNormal] at hn
  norm_num [special] at hf
  change DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal a ≤ _ at hn
  rw [far_eq]
  norm_num [price,farCeiling,special,farNormal]
  linarith only [hn,hf]

theorem merged_price {a : ℝ} (ha : a ∈ physicalDomain U) :
    basicCapacity .G U a/2+(price : ℝ)*a ≤ (mergedCeiling : ℝ) := by
  have h := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound DiskCovering.N23.Lower.Residual.R1.FiveRootPatchShallowCheck.merged_checked
    (Energy.SupportCapacity.ThirdRadius.concaveOn_capacity (Or.inr (Or.inl rfl)) U_pos U_lt_third)
      DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  norm_num [merged] at h
  norm_num [price,mergedCeiling,merged]
  linarith only [h]

theorem pair_price {z b c : ℝ} (hz : z ∈ physicalDomain U)
    (hb : b ∈ physicalDomain U) (hc : c ∈ physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarPatchPair.capacity (3/2) z b c+(price : ℝ)*(z+b+c) ≤
      2*(farCeiling : ℝ)+(mergedCeiling : ℝ) := by
  have hz' := merged_price hz
  have hb' := far_price hb
  have hc' := far_price hc
  unfold DiskCovering.N23.Lower.Geometry.SharedEarPatchPair.capacity
  linarith only [hz',hb',hc']

theorem numerical_budget :
    2*(normal.intercept : ℝ)+2*(portCeiling : ℝ)+2*(farCeiling : ℝ)+
      (mergedCeiling : ℝ)-(price : ℝ)*(1-7*(gapCap : ℝ)) < 996/1000 := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Residual.R1.FiveRootPatchShallowCheck.budget_checked
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
  exact hcast

end FiveRootPatchShallowPrice

namespace FiveRootPatchSeparatedPrice
open DiskCovering.N23.Lower.Residual.R1.FiveRootPatchSeparatedData

theorem normal_price {a : ℝ} (ha : a ∈ physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal a+(price : ℝ)*a ≤ (normal.intercept : ℝ) := by
  have h := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound DiskCovering.N23.Lower.Residual.R1.FiveRootPatchSeparatedCheck.normal_checked
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  norm_num [normal,price] at h ⊢
  linarith only [h]

theorem port_price {a : ℝ} (ha : a ∈ physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a+(price : ℝ)*a ≤ (portCeiling : ℝ) := by
  have hn := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound DiskCovering.N23.Lower.Residual.R1.FiveRootPatchSeparatedCheck.portNormal_checked
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hw := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound DiskCovering.N23.Lower.Residual.R1.FiveRootPatchSeparatedCheck.portWide_checked
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.concaveOn_wide DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  norm_num [portNormal] at hn
  norm_num [portWide] at hw
  change DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal a ≤ _ at hn
  change DiskCovering.N23.Lower.Geometry.SharedEarShadow.wide a ≤ _ at hw
  unfold DiskCovering.N23.Lower.Geometry.SharedEarShadow.port
  norm_num [price,portCeiling,portNormal,portWide]
  linarith only [hn,hw]

theorem far_eq {z a : ℝ} (hz : z ∈ physicalDomain U) (ha : a ∈ physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarPatchPair.far (radialT U z-7/4) a=
      DiskCovering.N23.Lower.Geometry.SharedEarJoint.value (11/8) z a/2+DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal a/4 := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hz).2.2.1
  have hV := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  have he : (3/2 : ℝ)/(DiskCovering.N23.Lower.Geometry.SharedEarJoint.mean (11/8) z a-0)=
      3/((radialT U z-7/4)+radialT U a-1) := by
    unfold DiskCovering.N23.Lower.Geometry.SharedEarJoint.mean DiskCovering.N23.Lower.Geometry.SharedEarJoint.radial
    rw [show (radialT U z-11/8+(radialT U a-11/8))/2-0 =
      ((radialT U z-7/4)+radialT U a-1)/2 by ring]
    field_simp [show (radialT U z-7/4)+radialT U a-1 ≠ 0 by linarith only [hT,hV]]
  unfold DiskCovering.N23.Lower.Geometry.SharedEarPatchPair.far DiskCovering.N23.Lower.Geometry.SharedEarJoint.value
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal basicCapacity profile Energy.SupportCapacity.BasicKind.shift Energy.SupportCapacity.BasicKind.span
  rw [he]
  ring_nf

theorem pair_price {z b c : ℝ} (hz : z ∈ physicalDomain U)
    (hb : b ∈ physicalDomain U) (hc : c ∈ physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarPatchPair.capacity (radialT U z-7/4) z b c+
      (price : ℝ)*(z+b+c) ≤ (pairCeiling : ℝ) := by
  have hm := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound DiskCovering.N23.Lower.Residual.R1.FiveRootPatchSeparatedCheck.merged_checked
    (Energy.SupportCapacity.ThirdRadius.concaveOn_capacity (Or.inr (Or.inl rfl)) U_pos U_lt_third)
      DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap hz
  have hb' := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound DiskCovering.N23.Lower.Residual.R1.FiveRootPatchSeparatedCheck.farNormal_checked
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap hb
  have hc' := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound DiskCovering.N23.Lower.Residual.R1.FiveRootPatchSeparatedCheck.farNormal_checked
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap hc
  have hjb := DiskCovering.N23.Lower.Geometry.SharedEarJointSound.affine_bound DiskCovering.N23.Lower.Residual.R1.FiveRootPatchSeparatedCheck.special_checked hz hb
  have hjc := DiskCovering.N23.Lower.Geometry.SharedEarJointSound.affine_bound DiskCovering.N23.Lower.Residual.R1.FiveRootPatchSeparatedCheck.special_checked hz hc
  norm_num [merged] at hm
  norm_num [farNormal] at hb' hc'
  norm_num [special] at hjb hjc
  change DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal b ≤ _ at hb'
  change DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal c ≤ _ at hc'
  unfold DiskCovering.N23.Lower.Geometry.SharedEarPatchPair.capacity
  rw [far_eq hz hb,far_eq hz hc]
  norm_num [pairCeiling,price,merged,special,farNormal]
  linarith only [hm,hb',hc',hjb,hjc]

theorem numerical_budget :
    2*(normal.intercept : ℝ)+2*(portCeiling : ℝ)+(pairCeiling : ℝ)-
      (price : ℝ)*(1-7*(gapCap : ℝ)) < 995/1000 := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Residual.R1.FiveRootPatchSeparatedCheck.budget_checked
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
  exact hcast

end FiveRootPatchSeparatedPrice
end
end DiskCovering.N23.Lower.Residual.R1
