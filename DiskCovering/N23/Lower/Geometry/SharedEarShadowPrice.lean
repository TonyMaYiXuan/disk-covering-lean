module

public import DiskCovering.N23.Lower.Geometry.SharedEarShadowCheck
public import DiskCovering.N23.Lower.Geometry.ShadowTangentSound
public import DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope

@[expose] public section

/-! The two strict-budget prices used by the 2026-11-21 proof. The
normal and wide profiles for P use the same rational anchor. Their
rounded prices sum exactly to four before the division by four. -/

namespace DiskCovering.N23.Lower.Geometry.SharedEarShadow
open Root (U)

open Energy.SupportCapacity
noncomputable section

theorem normal_affine {a : ℝ} (ha : a ∈ physicalDomain U) :
    normal a ≤ (2063 : ℝ)/10000-a := by
  have h := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound DiskCovering.N23.Lower.Geometry.SharedEarShadowCheck.normal_checked
    concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  norm_num [DiskCovering.N23.Lower.Geometry.SharedEarShadowData.normal] at h
  exact h

theorem port_affine {a : ℝ} (ha : a ∈ physicalDomain U) :
    port a ≤ (73 : ℝ)/400-a := by
  have hn := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound DiskCovering.N23.Lower.Geometry.SharedEarShadowCheck.portNormal_checked
    concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hw := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound DiskCovering.N23.Lower.Geometry.SharedEarShadowCheck.portWide_checked
    concaveOn_wide DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  norm_num [DiskCovering.N23.Lower.Geometry.SharedEarShadowData.portNormal] at hn
  norm_num [DiskCovering.N23.Lower.Geometry.SharedEarShadowData.portWide] at hw
  change normal a ≤ _ at hn
  change wide a ≤ _ at hw
  unfold port
  linarith only [hn,hw]

end
end DiskCovering.N23.Lower.Geometry.SharedEarShadow
