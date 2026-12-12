module

public import DiskCovering.N23.Lower.Geometry.ShadowTangentSound
public import DiskCovering.N23.Lower.Geometry.EarPriceCertificate
public import DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope

@[expose] public section

/-! Linear combinations of unchanged E/F/C/D tangent certificates.
The cap term is the same endpoint's full-footprint allowance. -/
namespace DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound
open Root (U U_lt_third U_pos gapCap upperRadiusQ)

open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.SharedEarShadow
noncomputable section

def cap (a : ℝ) : ℝ := a/2+basicCapacity .D U a/2

theorem cap_eq (a : ℝ) :
    cap a = a/2+Real.arcsin ((radialT U a)⁻¹)/(2*Real.pi) := by
  rw [cap,DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.supplement_eq]

theorem d_affine {d : Energy.SupportCapacity.TangentCertificate.Certificate}
    (h : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap d = true) (hk : d.kind = .D)
    {a : ℝ} (ha : a ∈ physicalDomain U) :
    basicCapacity .D U a ≤ (d.intercept : ℝ)-(d.price : ℝ)*a := by
  have hc : ConcaveOn ℝ (physicalDomain U) (basicCapacity d.kind U) := by
    rw [hk]
    exact Energy.SupportCapacity.ThirdRadius.concaveOn_capacity (by simp [Energy.SupportCapacity.ThirdRadius.Admissible]) U_pos U_lt_third
  simpa only [hk] using DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound h hc
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha

theorem normal_endpoint {e : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate}
    {d : Energy.SupportCapacity.TangentCertificate.Certificate} {price bound : ℚ}
    (he : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check e = true)
    (hd : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap d = true)
    (hek : e.kind = .E) (hdk : d.kind = .D) (hp : 0 ≤ price)
    (hprice : e.price+price*d.price/2 = price/2)
    (hbound : e.intercept+price*d.intercept/2 ≤ bound)
    {a : ℝ} (ha : a ∈ physicalDomain U) :
    pricedEnvelope .E U e.eta a+(price : ℝ)*cap a ≤ (bound : ℝ) := by
  have hE := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound he DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  rw [hek] at hE
  have hD := d_affine hd hdk ha
  have hpriceR : (e.price : ℝ)+(price : ℝ)*(d.price : ℝ)/2 = (price : ℝ)/2 := by
    exact_mod_cast hprice
  have hboundR : (e.intercept : ℝ)+(price : ℝ)*(d.intercept : ℝ)/2 ≤ (bound : ℝ) := by
    exact_mod_cast hbound
  have hm := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ price by exact_mod_cast hp)
  unfold cap
  linarith only [hE, hm, congrArg (fun x : ℝ => x*a) hpriceR, hboundR]

theorem port_raw {f c : Energy.SupportCapacity.TangentCertificate.Certificate} {price bound : ℚ}
    (hf : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap f = true)
    (hc : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap c = true)
    (hfk : f.kind = .F) (hck : c.kind = .C)
    (hprice : f.price+c.price = 4*price)
    (hbound : f.intercept+c.intercept ≤ 4*bound)
    {a : ℝ} (ha : a ∈ physicalDomain U) :
    port a+(price : ℝ)*a ≤ (bound : ℝ) := by
  have hF := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound hf
    (by simpa only [hfk] using concaveOn_normal) DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hC := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound hc
    (by simpa only [hck] using concaveOn_wide) DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  rw [hfk] at hF
  rw [hck] at hC
  have hp : (f.price : ℝ)+(c.price : ℝ) = 4*(price : ℝ) := by exact_mod_cast hprice
  have hb : (f.intercept : ℝ)+(c.intercept : ℝ) ≤ 4*(bound : ℝ) := by exact_mod_cast hbound
  change normal a ≤ (f.intercept : ℝ)-(f.price : ℝ)*a at hF
  change wide a ≤ (c.intercept : ℝ)-(c.price : ℝ)*a at hC
  unfold port
  linarith only [hF, hC, congrArg (fun x : ℝ => x*a) hp, hb]

theorem port_endpoint {f c d : Energy.SupportCapacity.TangentCertificate.Certificate} {price bound : ℚ}
    (hf : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap f = true)
    (hc : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap c = true)
    (hd : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap d = true)
    (hfk : f.kind = .F) (hck : c.kind = .C) (hdk : d.kind = .D) (hp : 0 ≤ price)
    (hprice : (f.price+c.price)/4+price*d.price/2 = price/2)
    (hbound : (f.intercept+c.intercept)/4+price*d.intercept/2 ≤ bound)
    {a : ℝ} (ha : a ∈ physicalDomain U) :
    port a+(price : ℝ)*cap a ≤ (bound : ℝ) := by
  have hF := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound hf
    (by simpa only [hfk] using concaveOn_normal) DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hC := DiskCovering.N23.Lower.Geometry.ShadowTangentSound.affine_bound hc
    (by simpa only [hck] using concaveOn_wide) DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  rw [hfk] at hF
  rw [hck] at hC
  have hD := d_affine hd hdk ha
  have hpriceR : ((f.price : ℝ)+(c.price : ℝ))/4+
      (price : ℝ)*(d.price : ℝ)/2 = (price : ℝ)/2 := by exact_mod_cast hprice
  have hboundR : ((f.intercept : ℝ)+(c.intercept : ℝ))/4+
      (price : ℝ)*(d.intercept : ℝ)/2 ≤ (bound : ℝ) := by exact_mod_cast hbound
  have hm := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ price by exact_mod_cast hp)
  change normal a ≤ (f.intercept : ℝ)-(f.price : ℝ)*a at hF
  change wide a ≤ (c.intercept : ℝ)-(c.price : ℝ)*a at hC
  unfold port cap
  linarith only [hF, hC, hm, congrArg (fun x : ℝ => x*a) hpriceR, hboundR]

end
end DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound
