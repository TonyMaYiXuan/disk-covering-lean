module

public import DiskCovering.N23.Lower.Geometry.FanSwitchPriceCertificate
public import DiskCovering.N23.Lower.Geometry.FanBandSound
public import DiskCovering.N23.Lower.Geometry.NormalFanPhase

@[expose] public section

/-! Exact local fan prices on the original arc and phase variables.
The two normal endpoints share the fan's one span and internal mass.
No endpoint arc or chord phase is separately replaced by a maximizing
geometry; the rational input only bounds their continuous envelopes. -/
namespace DiskCovering.N23.Lower.Geometry.FanSwitchPriceCertificate
open Root (U gapCap)

open Energy.SupportCapacity
noncomputable section

theorem point_value_upper {d : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate}
    (h : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d = true) :
    pricedEnvelope d.kind U d.eta d.anchor ≤ (pointValue d : ℝ) := by
  simpa only [pointValue,Rat.cast_add,Rat.cast_sub,Rat.cast_mul] using
    DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_upper h

theorem NonAdjacent.excludes {n h : ℚ} {d : NonAdjacent}
    (hc : d.check n h = true)
    {δ σ a b v w p q : ℝ}
    (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U)
    (hp : p ∈ Set.Icc (0 : ℝ) (1/2)) (hq : q ∈ Set.Icc (0 : ℝ) (1/2))
    (hva : v ≤ E U a p) (hvb : w ≤ E U b q)
    (hrva : (d.radius.ratio : ℝ)*v ≤ p) (hrvb : (d.radius.ratio : ℝ)*w ≤ q)
    (hδ : δ ≤ (d.radius.span : ℝ)) (hσ : σ ≤ (d.radius.inside : ℝ))
    (hresource : a+b+σ = δ)
    (hdemand : 1 ≤ 2*(eta : ℝ)+(price : ℝ)*(5*(gapCap : ℝ)-1)+4*(n : ℝ)+(h : ℝ)+
      (v-(eta : ℝ)*p)+(w-(eta : ℝ)*q)+(price : ℝ)*δ) : False := by
  rw [NonAdjacent.check,Bool.and_eq_true_iff] at hc
  rcases Bool.and_eq_true_iff.mp hc.2 with ⟨hpoint,hfacts⟩
  have hf := of_decide_eq_true hfacts
  have he := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.eta_mem hpoint
  have hq0 := (DiskCovering.N23.Lower.Geometry.FanBandCertificate.ratio_gate hc.1).1
  have hθ : (d.theta : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by exact_mod_cast hf.2.1.le, by exact_mod_cast hf.2.2.1⟩
  have hbalance : (d.theta : ℝ)*(d.normal.eta : ℝ)*(d.radius.ratio : ℝ)+1-d.theta =
      (eta : ℝ)*(d.radius.ratio : ℝ) := by exact_mod_cast hf.2.2.2.1
  have hva' := DiskCovering.N23.Lower.Geometry.NormalFanPhase.interpolated_net ha hp he hθ hq0 hbalance hva hrva
  have hvb' := DiskCovering.N23.Lower.Geometry.NormalFanPhase.interpolated_net hb hq he hθ hq0 hbalance hvb hrvb
  have hx := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.anchor_mem hpoint
  have ht₀ := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_le_tangent .E he hx ha
  have ht₁ := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_le_tangent .E he hx hb
  have hv := point_value_upper hpoint
  have hs := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope_sound hpoint
  rw [hf.1] at hv hs
  have hneg : envelopeFirst .E U d.normal.eta d.normal.anchor ≤ 0 := by
    have hlo : (0 : ℝ) ≤ (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.normal).lo := by
      exact_mod_cast hf.2.2.2.2.2.1
    linarith only [hs.1,hlo]
  have hnonneg : 0 ≤ (price : ℝ)+(d.theta : ℝ)*
      envelopeFirst .E U d.normal.eta d.normal.anchor := by
    have hh := mul_le_mul_of_nonneg_left hs.2 hθ.1
    have hp : (d.theta : ℝ)*((DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.normal).hi : ℝ) ≤
        (price : ℝ) := by exact_mod_cast hf.2.2.2.2.2.2.1
    nlinarith only [hh,hp]
  have hres : δ-(d.radius.inside : ℝ) ≤ a+b := by linarith only [hresource,hσ]
  have hres' := mul_le_mul_of_nonpos_left hres hneg
  have hresθ := mul_le_mul_of_nonneg_left hres' hθ.1
  have hδ' := mul_le_mul_of_nonneg_left hδ hnonneg
  have ht₀' := mul_le_mul_of_nonneg_left ht₀ hθ.1
  have ht₁' := mul_le_mul_of_nonneg_left ht₁ hθ.1
  have hv' := mul_le_mul_of_nonneg_left hv (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hθ.1)
  have hanchor : (d.normal.anchor : ℝ) = ((d.radius.span : ℝ)-(d.radius.inside : ℝ))/2 := by
    exact_mod_cast hf.2.2.2.2.1
  have hcancel := congrArg
    (fun x : ℝ => 2*(d.theta : ℝ)*envelopeFirst .E U d.normal.eta d.normal.anchor*x) hanchor
  have hbudget : 2*(eta : ℝ)+(price : ℝ)*(5*(gapCap : ℝ)-1)+4*(n : ℝ)+(h : ℝ)+
      2*(d.theta : ℝ)*(pointValue d.normal : ℝ)+(price : ℝ)*(d.radius.span : ℝ) < 1 := by
    exact_mod_cast hf.2.2.2.2.2.2.2
  nlinarith only [hdemand,hva',hvb',ht₀',ht₁',hv',hresθ,hδ',hcancel,hbudget]

theorem Flanking.bound {d : Flanking} (hc : d.check = true)
    {δ σ a z v p : ℝ}
    (ha : a ∈ physicalDomain U) (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hview : v ≤ E U a p) (hratio : (d.radius.ratio : ℝ)*v ≤ p)
    (hδ : δ ≤ (d.radius.span : ℝ)) (hσ : σ ≤ (d.radius.inside : ℝ))
    (hresource : a+z+σ = δ) :
    v-(eta : ℝ)*p+(price : ℝ)*δ-(d.weight : ℝ)*z < (d.limit : ℝ) := by
  rw [Flanking.check,Bool.and_eq_true_iff] at hc
  rcases Bool.and_eq_true_iff.mp hc.2 with ⟨hpoint,hfacts⟩
  have hf := of_decide_eq_true hfacts
  have he := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.eta_mem hpoint
  have hθ : (d.theta : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by exact_mod_cast hf.2.1.le, by exact_mod_cast hf.2.2.1⟩
  have hbalance : (d.theta : ℝ)*(d.normal.eta : ℝ)*(d.radius.ratio : ℝ)+1-d.theta =
      (eta : ℝ)*(d.radius.ratio : ℝ) := by exact_mod_cast hf.2.2.2.1
  have hnet := DiskCovering.N23.Lower.Geometry.NormalFanPhase.interpolated_net ha hp he hθ
    (DiskCovering.N23.Lower.Geometry.FanBandCertificate.ratio_gate hc.1).1 hbalance hview hratio
  have he' := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound hpoint DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  rw [hf.1] at he'
  have hθe := mul_le_mul_of_nonneg_left he' hθ.1
  have hw : (0 : ℝ) ≤ d.weight := by exact_mod_cast hf.2.2.2.2.1
  have hwprice : (d.weight : ℝ) ≤ price := by exact_mod_cast hf.2.2.2.2.2.1
  have hweight : (d.theta : ℝ)*(d.normal.price : ℝ) = (d.weight : ℝ) := by
    exact_mod_cast hf.2.2.2.2.2.2.1
  have hδ' := mul_le_mul_of_nonneg_left hδ (sub_nonneg.mpr hwprice)
  have hσ' := mul_le_mul_of_nonneg_left hσ hw
  have hres := congrArg (fun x : ℝ => (d.weight : ℝ)*x) hresource
  have hweighta := congrArg (fun x : ℝ => x*a) hweight
  have hbudget : (d.theta : ℝ)*(d.normal.intercept : ℝ)+
      ((price : ℝ)-(d.weight : ℝ))*(d.radius.span : ℝ)+
      (d.weight : ℝ)*(d.radius.inside : ℝ) < (d.limit : ℝ) := by
    exact_mod_cast hf.2.2.2.2.2.2.2
  nlinarith only [hnet,hθe,hδ',hσ',hres,hweighta,hbudget]

end
end DiskCovering.N23.Lower.Geometry.FanSwitchPriceCertificate
