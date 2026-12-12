module

public import DiskCovering.N23.Lower.Geometry.SixTwoLongCheck
public import DiskCovering.N23.Lower.Geometry.FanTangentSound
public import DiskCovering.N23.Lower.Geometry.NormalAnchorSound
public import DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound
public import DiskCovering.N23.Lower.Geometry.SharedEarPhaseGap
public import DiskCovering.N23.Lower.Geometry.SharedEarPhaseSharp

@[expose] public section

/-! The six fixed supporting prices for the two-three-step-fan branch.
Each bound holds on the full original closed arc or radial domain. -/
namespace DiskCovering.N23.Lower.Geometry.SixTwoLongPrice
open Root (U U_pos gapCap)
open DiskCovering.Geometry.Basic (length length_nonneg)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.N23.Lower.Geometry.SharedEarShadow
open DiskCovering.N23.Lower.Geometry.SixTwoLongData DiskCovering.N23.Lower.Geometry.SixTwoLongCheck
noncomputable section

theorem inside_normal {a : ℝ} (ha : a ∈ physicalDomain U) :
    (8273/10000 : ℝ)*pricedEnvelope .E U (64143/1000000) a+
      (13567/20000 : ℝ)*a ≤ (insideNBound : ℝ) := by
  have h := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound insideNE_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have h' := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 8273/10000)
  have hp : (8273/10000 : ℝ)*(insideNE.price : ℝ) = 13567/20000 := by
    have hcast := congrArg (fun q : ℚ => (q : ℝ)) coefficient_gates.1
    norm_num [Rat.cast_div,Rat.cast_one,Rat.cast_zero,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_pow] at hcast ⊢
    exact hcast
  have hb : (8273/10000 : ℝ)*(insideNE.intercept : ℝ) ≤ (insideNBound : ℝ) := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr coefficient_gates.2.1
    norm_num [Rat.cast_div,Rat.cast_one,Rat.cast_zero,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_pow] at hcast ⊢
    exact hcast
  rw [show insideNE.kind = .E from rfl,
    show (insideNE.eta : ℝ) = 64143/1000000 by norm_num [insideNE]] at h'
  have hpa := congrArg (fun x : ℝ => x*a) hp
  nlinarith only [h',hpa,hb]

theorem inside_port {a : ℝ} (ha : a ∈ physicalDomain U) :
    port a-(44271/50000 : ℝ)*normal a/4+(13567/20000 : ℝ)*a ≤ (insidePBound : ℝ) := by
  have hn := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound insidePF_checked
    concaveOn_normal DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hw := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound insidePC_checked
    concaveOn_wide DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hp : ((5729/50000 : ℝ)*(insidePF.price : ℝ)+(insidePC.price : ℝ))/4 = 13567/20000 := by
    have hcast := congrArg (fun q : ℚ => (q : ℝ)) coefficient_gates.2.2.1
    norm_num [Rat.cast_div,Rat.cast_one,Rat.cast_zero,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_pow] at hcast ⊢
    exact hcast
  have hb : ((5729/50000 : ℝ)*(insidePF.intercept : ℝ)+(insidePC.intercept : ℝ))/4 ≤
      (insidePBound : ℝ) := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr coefficient_gates.2.2.2.1
    norm_num [Rat.cast_div,Rat.cast_one,Rat.cast_zero,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_pow] at hcast ⊢
    exact hcast
  change normal a ≤ (insidePF.intercept : ℝ)-(insidePF.price : ℝ)*a at hn
  change wide a ≤ (insidePC.intercept : ℝ)-(insidePC.price : ℝ)*a at hw
  unfold port
  have hpa := congrArg (fun x : ℝ => x*a) hp
  nlinarith only [hn,hw,hpa,hb]

theorem outside_normal {a : ℝ} (ha : a ∈ physicalDomain U) :
    pricedEnvelope .E U (16367/200000) a+(186093/100000 : ℝ)*a ≤ (outsideNBound : ℝ) := by
  have h := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound outsideNE_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hb : (outsideNE.intercept : ℝ) ≤ (outsideNBound : ℝ) := by
    exact_mod_cast coefficient_gates.2.2.2.2.1
  rw [show outsideNE.kind = .E from rfl,
    show (outsideNE.eta : ℝ) = 16367/200000 by norm_num [outsideNE],
    show (outsideNE.price : ℝ) = 186093/100000 by norm_num [outsideNE]] at h
  linarith only [h,hb]

theorem outside_port {a : ℝ} (ha : a ∈ physicalDomain U) :
    port a+(186093/100000 : ℝ)*a ≤ (outsidePBound : ℝ) := by
  have hp : outsidePF.price + outsidePC.price = 4*(186093/100000) := by
    linarith only [coefficient_gates.2.2.2.2.2.1]
  have hb : outsidePF.intercept + outsidePC.intercept ≤ 4*outsidePBound := by
    linarith only [coefficient_gates.2.2.2.2.2.2.1]
  simpa only [Rat.cast_div,Rat.cast_ofNat] using
    DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.port_raw outsidePF_checked outsidePC_checked rfl rfl hp hb ha

theorem fan_normal {x : ℝ} (hx : x ∈ DiskCovering.N23.Lower.Geometry.FanFootprint.turnDomain) :
    (59129/50000 : ℝ)*DiskCovering.N23.Lower.Geometry.FanFootprint.turn x+
      2*(1727/10000 : ℝ)*(67179/100000 : ℝ)*x ≤ (fanNNBound : ℝ) := by
  convert DiskCovering.N23.Lower.Geometry.FanTangent.affine_bound fanNN_checked hx using 1 <;> norm_num [fanNN,fanNNBound]

theorem fan_port {x : ℝ} (hx : x ∈ DiskCovering.N23.Lower.Geometry.FanFootprint.turnDomain) :
    (59129/50000 : ℝ)*DiskCovering.N23.Lower.Geometry.FanFootprint.turn x+(44271/100000 : ℝ)*x ≤ (fanPPBound : ℝ) := by
  convert DiskCovering.N23.Lower.Geometry.FanTangent.affine_bound fanPP_checked hx using 1 <;> norm_num [fanPP,fanPPBound]

theorem normal_at_endpoint {A B : Point} {a p : ℝ}
    (ha : a ∈ physicalDomain U) (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hA : U < length A) (hE : viewShare A B ≤ E U a p)
    (hphase : Real.sin (Real.pi*p) = edgeLength A B/(2*U)) :
    viewShare A B-(16367/200000 : ℝ)*p ≤
      (8273/10000 : ℝ)*pricedEnvelope .E U (64143/1000000) a+
      (1727/10000 : ℝ)*(67179/100000 : ℝ)*(Real.arcsin (U/length A)/Real.pi) := by
  have h := DiskCovering.N23.Lower.Geometry.NormalAnchor.actual normalAnchor_checked ha hp hA hE hphase
  have hx : 0 ≤ Real.arcsin (U/length A)/Real.pi := by
    apply div_nonneg _ Real.pi_pos.le
    have hr : 0 ≤ U/length A := div_nonneg U_pos.le (length_nonneg A)
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hr
  have hh := DiskCovering.N23.Lower.Geometry.NormalHomogeneous.mixed_normal_net (e := 64143/1000000)
    (μ := 1727/10000) (η := 16367/200000) ha hp (by norm_num) (by norm_num) hx
    (show (normalAnchor.betaUpper : ℝ) ≤ 67179/100000 by norm_num [normalAnchor])
    (by norm_num [normalAnchor]) hE h
  convert hh using 1
  ring

theorem endpoint_angle_lower {d : ℝ} (hd : 0 < d) (hdu : d ≤ 3*U) :
    (27/250 : ℝ) ≤ Real.arcsin (U/d)/Real.pi := by
  have hs := Energy.SupportCapacity.TangentCertificate.checkSinPi_sound endpoint_checked
  have hg : (endpointSin.hi : ℝ) < (1/3 : ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr endpoint_gate
  have hratio : (1/3 : ℝ) ≤ U/d := (le_div_iff₀ hd).mpr (by nlinarith only [hdu])
  have hh := Real.arcsin_le_arcsin ((hs.2.trans hg.le).trans hratio)
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at hh
  rw [Real.arcsin_sin (by nlinarith only [Real.pi_pos])
    (by nlinarith only [Real.pi_pos])] at hh
  exact (le_div_iff₀ Real.pi_pos).mpr (by nlinarith only [hh])

theorem phase_price_condition : (16367/200000 : ℝ) ≤ Real.pi*(27/500)/2 := by
  linarith only [Real.pi_gt_d20]

theorem phase_endpoint_extra :
    2*(16367/200000 : ℝ)^2/(96/5)*(1/(27/500 : ℝ)-1/(8/125 : ℝ)) < 1/250 := by
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_zero,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_pow] using (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Geometry.SixTwoLongCheck.endpoint_extra

theorem nn_budget :
    4*(insideNBound : ℝ)+2*(fanNNBound : ℝ)+4*(outsidePBound : ℝ)+
      (59129/50000 : ℝ)*(2*(gapCap : ℝ)-1)+(13567/20000 : ℝ)*(6*(gapCap : ℝ)-1)+
      16367/200000+2*(16367/200000 : ℝ)^2/((96/5)*(8/125)) < 4997/5000 := by
  have h := DiskCovering.N23.Lower.Geometry.SixTwoLongCheck.nn_budget
  unfold DiskCovering.N23.Lower.Geometry.SixTwoLongCheck.baseline at h
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr h
  norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_zero,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_pow] at hcast
  convert hcast using 1
  ring

theorem pp_budget :
    4*(insidePBound : ℝ)+2*(fanPPBound : ℝ)+4*(outsideNBound : ℝ)+
      (59129/50000 : ℝ)*(2*(gapCap : ℝ)-1)+(13567/20000 : ℝ)*(6*(gapCap : ℝ)-1)+
      16367/200000+2*(16367/200000 : ℝ)^2/((96/5)*(8/125)) < 4997/5000 := by
  have h := DiskCovering.N23.Lower.Geometry.SixTwoLongCheck.pp_budget
  unfold DiskCovering.N23.Lower.Geometry.SixTwoLongCheck.baseline at h
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr h
  norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_zero,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_pow] at hcast
  convert hcast using 1
  ring

end
end DiskCovering.N23.Lower.Geometry.SixTwoLongPrice
