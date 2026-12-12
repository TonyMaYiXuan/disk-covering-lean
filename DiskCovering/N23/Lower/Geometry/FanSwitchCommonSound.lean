module

public import DiskCovering.N23.Lower.Geometry.FanSwitchCommonCheck
public import DiskCovering.N23.Lower.Geometry.RepeatedShadowTangent
public import DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope

@[expose] public section

/-! The two common original-owner prices in the repeated eight-wheel.
The normal and merged signed NN envelopes use the one fixed phase price
and the one fixed owner-arc price throughout the fan-switch argument. -/
namespace DiskCovering.N23.Lower.Geometry.FanSwitchCommonSound
open Root (U)

open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.FanSwitchCommonData DiskCovering.N23.Lower.Geometry.FanSwitchCommonCheck
noncomputable section

theorem normal_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    pricedEnvelope .E U (183/1000) a ≤
      (normal.intercept : ℝ)-(123/100 : ℝ)*a := by
  simpa only [DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal, Rat.cast_div, Rat.cast_ofNat] using
    DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound normal_checked DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha

theorem repeated_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value (183/1000) a ≤
      (repeatedCost : ℝ)-(123/100 : ℝ)*a := by
  simpa only [DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.repeated, Rat.cast_div, Rat.cast_ofNat] using
    DiskCovering.N23.Lower.Geometry.RepeatedShadowTangent.affine_bound repeated_checked repeated_gate
      DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha

end
end DiskCovering.N23.Lower.Geometry.FanSwitchCommonSound
