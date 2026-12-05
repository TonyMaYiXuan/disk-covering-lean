module

public import DiskCovering.N23.Lower.R1.FiveRootPriceCheck
public import DiskCovering.N23.Lower.Geometry.ShadowTangentSound
public import DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope

@[expose] public section

/-! The two final N/P prices of the shared-patch reduction are proved
on the entire physical arc domain. Both components of the port use the
same original arc and the same supplied tangent anchor. -/

namespace DiskCovering.N23.R1.FiveRootPrice

open SupportCapacity
noncomputable section

theorem normal_price {a : ℝ} (ha : a ∈ physicalDomain U) :
    Geometry.SharedEarShadow.normal a+(123/100)*a ≤ 222/1000 := by
  have h := Geometry.ShadowTangentSound.affine_bound
    FiveRootPriceCheck.normal_checked Geometry.SharedEarShadow.concaveOn_normal
    Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  norm_num [FiveRootPriceData.normal] at h
  linarith only [h]

theorem port_price {a : ℝ} (ha : a ∈ physicalDomain U) :
    Geometry.SharedEarShadow.port a+(123/100)*a ≤ 19767/100000 := by
  have hn := Geometry.ShadowTangentSound.affine_bound
    FiveRootPriceCheck.portNormal_checked Geometry.SharedEarShadow.concaveOn_normal
    Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hw := Geometry.ShadowTangentSound.affine_bound
    FiveRootPriceCheck.portWide_checked Geometry.SharedEarShadow.concaveOn_wide
    Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  norm_num [FiveRootPriceData.portNormal] at hn
  norm_num [FiveRootPriceData.portWide] at hw
  change Geometry.SharedEarShadow.normal a ≤ _ at hn
  change Geometry.SharedEarShadow.wide a ≤ _ at hw
  unfold Geometry.SharedEarShadow.port
  linarith only [hn,hw]

end
end DiskCovering.N23.R1.FiveRootPrice
