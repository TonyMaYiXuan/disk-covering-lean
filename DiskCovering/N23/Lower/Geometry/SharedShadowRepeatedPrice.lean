module

public import DiskCovering.N23.Lower.Geometry.SharedShadowRepeatedCheck
public import DiskCovering.N23.Lower.Geometry.ShadowTangentSound
public import DiskCovering.N23.Lower.Geometry.RepeatedShadowTangent
public import DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope

@[expose] public section

/-! The three scalar affine bounds used for a true seven-root NN repeat.
The point payloads retain the supplied anchors .064456, .061583, .059461.
Concavity and the full-domain error rectangles are proved separately. -/
namespace DiskCovering.N23.Lower.Geometry.SharedShadowRepeatedPrice
open Root (U gapCap)

open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.SharedEarShadow
open DiskCovering.N23.Lower.Geometry.SharedShadowRepeatedData DiskCovering.N23.Lower.Geometry.SharedShadowRepeatedCheck
noncomputable section

theorem normal_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    pricedEnvelope .E U (19/200) a ≤ (34807/200000 : ℝ)-(99/100 : ℝ)*a := by
  simpa only [DiskCovering.N23.Lower.Geometry.SharedShadowRepeatedData.normal, Rat.cast_div, Rat.cast_ofNat] using!
    DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound normal_checked DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha

theorem port_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    port a ≤ (181677/1000000 : ℝ)-(99/100 : ℝ)*a := by
  have hn := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound portNormal_checked
    concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hw := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound portWide_checked
    concaveOn_wide DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have he : (portNormal.price : ℝ)+(portWide.price : ℝ) = 4*(99/100 : ℝ) := by
    have castBound := congrArg (fun q : ℚ => (q : ℝ)) port_gate.1
    norm_num only [price, portCost, normalCost, repeatedCost, eta, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  have hc : (portNormal.intercept : ℝ)+(portWide.intercept : ℝ) ≤
      4*(181677/1000000 : ℝ) := by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr port_gate.2
    norm_num only [price, portCost, normalCost, repeatedCost, eta, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  change DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal a ≤ (portNormal.intercept : ℝ)-(portNormal.price : ℝ)*a at hn
  change DiskCovering.N23.Lower.Geometry.SharedEarShadow.wide a ≤ (portWide.intercept : ℝ)-(portWide.price : ℝ)*a at hw
  have hp := congrArg (fun p : ℝ => p * a) he
  unfold DiskCovering.N23.Lower.Geometry.SharedEarShadow.port
  linarith only [hn,hw,hp,hc]

theorem repeated_bound {a : ℝ} (ha : a ∈ physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value (19/200) a ≤
      (110083/500000 : ℝ)-(99/100 : ℝ)*a := by
  simpa only [DiskCovering.N23.Lower.Geometry.SharedShadowRepeatedData.repeated,price,repeatedCost,
    Rat.cast_div, Rat.cast_ofNat] using!
    DiskCovering.N23.Lower.Geometry.RepeatedShadowTangent.affine_bound repeated_checked repeated_gate
      DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha

theorem budget :
    4*(34807/200000 : ℝ)+2*(181677/1000000 : ℝ)+110083/500000+
      (3/2)*(19/200)+(19/200)^2/(16*(8/125))+
      (99/100)*(7*(gapCap : ℝ)-1) < 999/1000 := by
  have castBound := (Rat.cast_lt (K:=ℝ)).mpr budget_checked
  norm_num only [price, portCost, normalCost, repeatedCost, eta, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
    Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
  exact castBound

end
end DiskCovering.N23.Lower.Geometry.SharedShadowRepeatedPrice
