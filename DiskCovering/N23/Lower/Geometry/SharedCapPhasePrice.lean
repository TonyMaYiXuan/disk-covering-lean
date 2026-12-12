module

public import DiskCovering.N23.Lower.Geometry.SharedCapPhaseCheck
public import DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound

@[expose] public section

/-! Complete-domain prices at the supplied R2 cap tangent anchors.
Generated proof glue; the continuous kernel is a separate module. -/
namespace DiskCovering.N23.Lower.Geometry.SharedCapPhasePrice
open Root (U gapCap)
open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.SharedCapPhaseData DiskCovering.N23.Lower.Geometry.SharedCapPhaseCheck DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound
noncomputable section

theorem sixNormal {a : ℝ} (ha : a ∈ physicalDomain U) :
    pricedEnvelope .E U (83 / 2000) a+((903 / 1000) : ℝ)*a ≤ ((185507 / 1000000) : ℝ) := by
  have h := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sixNormalE_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hg : (sixNormalE.intercept : ℝ) ≤ ((185507 / 1000000) : ℝ) := by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr sixNormal_gate
    norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  norm_num [sixNormalE] at h hg ⊢
  linarith only [h,hg]

theorem sixPort {a : ℝ} (ha : a ∈ physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a+((903 / 1000) : ℝ)*a ≤ ((88281 / 500000) : ℝ) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using!
    port_raw sixPortF_checked sixPortC_checked rfl rfl sixPort_gate.1 sixPort_gate.2 ha

theorem sixCap {a : ℝ} (ha : a ∈ physicalDomain U) :
    pricedEnvelope .E U (83 / 2000) a+((903 / 1000) : ℝ)*cap a ≤ ((1677 / 8000) : ℝ) := by
  simpa only [sixCapE, Rat.cast_div, Rat.cast_ofNat] using!
    normal_endpoint sixCapE_checked sixCapD_checked rfl rfl (by norm_num)
      sixCap_gate.1 sixCap_gate.2 ha

theorem sevenNormal {a : ℝ} (ha : a ∈ physicalDomain U) :
    pricedEnvelope .E U (21 / 250) a+((151 / 100) : ℝ)*a ≤ ((53501 / 250000) : ℝ) := by
  have h := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound sevenNormalE_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hg : (sevenNormalE.intercept : ℝ) ≤ ((53501 / 250000) : ℝ) := by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr sevenNormal_gate
    norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  norm_num [sevenNormalE] at h hg ⊢
  linarith only [h,hg]

theorem sevenCap {a : ℝ} (ha : a ∈ physicalDomain U) :
    pricedEnvelope .E U (21 / 250) a+((151 / 100) : ℝ)*cap a ≤ ((48091 / 200000) : ℝ) := by
  simpa only [sevenCapE, Rat.cast_div, Rat.cast_ofNat] using!
    normal_endpoint sevenCapE_checked sevenCapD_checked rfl rfl (by norm_num)
      sevenCap_gate.1 sevenCap_gate.2 ha

theorem mixedNormal {a : ℝ} (ha : a ∈ physicalDomain U) :
    pricedEnvelope .E U 0 a+((3 / 2) : ℝ)*a ≤ ((24171 / 100000) : ℝ) := by
  have h := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound mixedNormalE_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hg : (mixedNormalE.intercept : ℝ) ≤ ((24171 / 100000) : ℝ) := by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr mixedNormal_gate
    norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  norm_num [mixedNormalE] at h hg ⊢
  linarith only [h,hg]

theorem mixedCap {a : ℝ} (ha : a ∈ physicalDomain U) :
    pricedEnvelope .E U 0 a+((3 / 2) : ℝ)*cap a ≤ ((266489 / 1000000) : ℝ) := by
  simpa only [mixedCapE, Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat] using!
    normal_endpoint mixedCapE_checked mixedCapD_checked rfl rfl (by norm_num)
      mixedCap_gate.1 mixedCap_gate.2 ha

theorem mixedPort {a : ℝ} (ha : a ∈ physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a+((3 / 2) : ℝ)*cap a ≤ ((7783 / 31250) : ℝ) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using!
    port_endpoint mixedPortF_checked mixedPortC_checked mixedPortD_checked rfl rfl rfl (by norm_num)
      mixedPort_gate.1 mixedPort_gate.2 ha

theorem six_normal_budget : (3*(185507/1000000)+2*(88281/500000)+2*(1677/8000)+(3/2)*(83/2000)+(83/2000)^2/(16*(8/125))+(903/1000)*(7*gapCap-1) : ℝ) < 999/1000 := by
  have castBound := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Geometry.SharedCapPhaseCheck.six_normal_budget
  norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
    Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
  exact castBound

theorem seven_disjoint_budget : (3*(53501/250000)+4*(48091/200000)+2*(21/250)+(151/100)*(6*gapCap-1) : ℝ) < 991/1000 := by
  have castBound := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Geometry.SharedCapPhaseCheck.seven_disjoint_budget
  norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
    Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
  exact castBound

theorem six_disjoint_budget : (3*(24171/100000)+2*(266489/1000000)+2*(31132/125000)+(3/2)*(6*gapCap-1) : ℝ) < 981/1000 := by
  have castBound := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Geometry.SharedCapPhaseCheck.six_disjoint_budget
  norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
    Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
  exact castBound

end
end DiskCovering.N23.Lower.Geometry.SharedCapPhasePrice
