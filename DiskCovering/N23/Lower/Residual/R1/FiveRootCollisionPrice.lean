module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionCheck
public import DiskCovering.N23.Lower.Geometry.SharedEarJointSound
public import DiskCovering.N23.Lower.Geometry.SharedEarCollision

@[expose] public section

/-! The supplied 1.123 supporting plane for a genuine repeated N/P
pair. The pair keeps its shared arc once and its far arc once. -/

namespace DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionPrice
open Root (U U_lt_third U_pos gapCap)

open Energy.SupportCapacity DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionData
noncomputable section

theorem normal_price {a : ℝ} (ha : a ∈ physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal a+(price : ℝ)*a ≤ (normal.intercept : ℝ) := by
  have h := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionCheck.normal_checked
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  norm_num [normal,price] at h ⊢
  linarith only [h]

theorem port_price {a : ℝ} (ha : a ∈ physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a+(price : ℝ)*a ≤ (portCeiling : ℝ) := by
  have hn := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionCheck.portNormal_checked
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hw := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionCheck.portWide_checked
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.concaveOn_wide DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  norm_num [portNormal] at hn
  norm_num [portWide] at hw
  change DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal a ≤ _ at hn
  change DiskCovering.N23.Lower.Geometry.SharedEarShadow.wide a ≤ _ at hw
  unfold DiskCovering.N23.Lower.Geometry.SharedEarShadow.port
  norm_num [price,portCeiling,portNormal,portWide]
  linarith only [hn,hw]

theorem pair_price {z b : ℝ} (hz : z ∈ physicalDomain U) (hb : b ∈ physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarCollision.normalPatch z b+(price : ℝ)*(z+b) ≤ (pairCeiling : ℝ) := by
  have hn := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionCheck.nearNormal_checked
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap hz
  have hm := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionCheck.merged_checked
    (Energy.SupportCapacity.ThirdRadius.concaveOn_capacity (Or.inr (Or.inl rfl)) U_pos U_lt_third)
      DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap hz
  have hf := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionCheck.farNormal_checked
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap hb
  have hj := DiskCovering.N23.Lower.Geometry.SharedEarJointSound.affine_bound DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionCheck.common_checked hz hb
  norm_num [nearNormal] at hn
  norm_num [merged] at hm
  norm_num [farNormal] at hf
  norm_num [common] at hj
  change DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal z ≤ _ at hn
  change DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal b ≤ _ at hf
  unfold DiskCovering.N23.Lower.Geometry.SharedEarCollision.normalPatch
  norm_num [price,pairCeiling,nearNormal,merged,common,farNormal]
  linarith only [hn,hm,hf,hj]

theorem numerical_budget :
    (normal.intercept : ℝ)+4*(portCeiling : ℝ)+(pairCeiling : ℝ)-
      (price : ℝ)*(1-7*(gapCap : ℝ)) < 999/1000 := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionCheck.budget_checked
  norm_num only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat] at hcast
  exact hcast

end
end DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionPrice
