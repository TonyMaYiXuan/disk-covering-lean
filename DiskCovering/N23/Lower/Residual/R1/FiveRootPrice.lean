module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPriceCheck
public import DiskCovering.N23.Lower.Geometry.ShadowTangentSound
public import DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope

@[expose] public section

/-! The two final N/P prices of the shared-patch reduction are proved
on the entire physical arc domain. Both components of the port use the
same original arc and the same supplied tangent anchor. -/

namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPrice
open Root (U)

open Energy.SupportCapacity
noncomputable section

theorem normal_price {a : ℝ} (ha : a ∈ physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal a+(123/100)*a ≤ 222/1000 := by
  have h := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound
    DiskCovering.N23.Lower.Residual.R1.FiveRootPriceCheck.normal_checked DiskCovering.N23.Lower.Geometry.SharedEarShadow.concaveOn_normal
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  norm_num [DiskCovering.N23.Lower.Residual.R1.FiveRootPriceData.normal] at h
  linarith only [h]

theorem port_price {a : ℝ} (ha : a ∈ physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a+(123/100)*a ≤ 19767/100000 := by
  have hn := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound
    DiskCovering.N23.Lower.Residual.R1.FiveRootPriceCheck.portNormal_checked DiskCovering.N23.Lower.Geometry.SharedEarShadow.concaveOn_normal
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hw := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound
    DiskCovering.N23.Lower.Residual.R1.FiveRootPriceCheck.portWide_checked DiskCovering.N23.Lower.Geometry.SharedEarShadow.concaveOn_wide
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  norm_num [DiskCovering.N23.Lower.Residual.R1.FiveRootPriceData.portNormal] at hn
  norm_num [DiskCovering.N23.Lower.Residual.R1.FiveRootPriceData.portWide] at hw
  change DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal a ≤ _ at hn
  change DiskCovering.N23.Lower.Geometry.SharedEarShadow.wide a ≤ _ at hw
  unfold DiskCovering.N23.Lower.Geometry.SharedEarShadow.port
  linarith only [hn,hw]

end
end DiskCovering.N23.Lower.Residual.R1.FiveRootPrice
