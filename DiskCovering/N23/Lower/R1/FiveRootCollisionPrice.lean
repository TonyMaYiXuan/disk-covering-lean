module

public import DiskCovering.N23.Lower.R1.FiveRootCollisionCheck
public import DiskCovering.N23.Lower.Geometry.SharedEarJointSound
public import DiskCovering.N23.Lower.Geometry.SharedEarCollision

@[expose] public section

/-! The supplied 1.123 supporting plane for a genuine repeated N/P
pair. The pair keeps its shared arc once and its far arc once. -/

namespace DiskCovering.N23.R1.FiveRootCollisionPrice

open SupportCapacity FiveRootCollisionData
noncomputable section

theorem normal_price {a : ℝ} (ha : a ∈ physicalDomain U) :
    Geometry.SharedEarShadow.normal a+(price : ℝ)*a ≤ (normal.intercept : ℝ) := by
  have h := Geometry.ShadowTangentSound.affine_bound FiveRootCollisionCheck.normal_checked
    Geometry.SharedEarShadow.concaveOn_normal Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  norm_num [normal,price] at h ⊢
  linarith only [h]

theorem port_price {a : ℝ} (ha : a ∈ physicalDomain U) :
    Geometry.SharedEarShadow.port a+(price : ℝ)*a ≤ (portCeiling : ℝ) := by
  have hn := Geometry.ShadowTangentSound.affine_bound FiveRootCollisionCheck.portNormal_checked
    Geometry.SharedEarShadow.concaveOn_normal Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hw := Geometry.ShadowTangentSound.affine_bound FiveRootCollisionCheck.portWide_checked
    Geometry.SharedEarShadow.concaveOn_wide Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  norm_num [portNormal] at hn
  norm_num [portWide] at hw
  change Geometry.SharedEarShadow.normal a ≤ _ at hn
  change Geometry.SharedEarShadow.wide a ≤ _ at hw
  unfold Geometry.SharedEarShadow.port
  norm_num [price,portCeiling,portNormal,portWide]
  linarith only [hn,hw]

theorem pair_price {z b : ℝ} (hz : z ∈ physicalDomain U) (hb : b ∈ physicalDomain U) :
    Geometry.SharedEarCollision.normalPatch z b+(price : ℝ)*(z+b) ≤ (pairCeiling : ℝ) := by
  have hn := Geometry.ShadowTangentSound.affine_bound FiveRootCollisionCheck.nearNormal_checked
    Geometry.SharedEarShadow.concaveOn_normal Geometry.CapEndpointEnvelope.maxArc_le_gapCap hz
  have hm := Geometry.ShadowTangentSound.affine_bound FiveRootCollisionCheck.merged_checked
    (ThirdRadius.concaveOn_capacity (Or.inr (Or.inl rfl)) U_pos U_lt_third)
      Geometry.CapEndpointEnvelope.maxArc_le_gapCap hz
  have hf := Geometry.ShadowTangentSound.affine_bound FiveRootCollisionCheck.farNormal_checked
    Geometry.SharedEarShadow.concaveOn_normal Geometry.CapEndpointEnvelope.maxArc_le_gapCap hb
  have hj := Geometry.SharedEarJointSound.affine_bound FiveRootCollisionCheck.common_checked hz hb
  norm_num [nearNormal] at hn
  norm_num [merged] at hm
  norm_num [farNormal] at hf
  norm_num [common] at hj
  change Geometry.SharedEarShadow.normal z ≤ _ at hn
  change Geometry.SharedEarShadow.normal b ≤ _ at hf
  unfold Geometry.SharedEarCollision.normalPatch
  norm_num [price,pairCeiling,nearNormal,merged,common,farNormal]
  linarith only [hn,hm,hf,hj]

theorem numerical_budget :
    (normal.intercept : ℝ)+4*(portCeiling : ℝ)+(pairCeiling : ℝ)-
      (price : ℝ)*(1-7*(gapCap : ℝ)) < 999/1000 := by
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr FiveRootCollisionCheck.budget_checked
  norm_num only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat] at hcast
  exact hcast

end
end DiskCovering.N23.R1.FiveRootCollisionPrice
