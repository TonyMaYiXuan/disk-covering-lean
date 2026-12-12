module

public import DiskCovering.N23.Lower.Geometry.SharedCapPhaseData
meta import DiskCovering.N23.Lower.Geometry.EarPriceCertificate
meta import DiskCovering.N23.Lower.Geometry.SharedCapPhaseData
meta import DiskCovering.N23.Root.Constants

@[expose] public section

/-! Exact point checks and affine coefficient equalities only. -/
namespace DiskCovering.N23.Lower.Geometry.SharedCapPhaseCheck
open Root (gapCap upperRadiusQ)
open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.SharedCapPhaseData

theorem sixNormalE_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixNormalE = true := by
  native_decide

theorem sixNormal_gate : sixNormalE.intercept ≤ (185507 / 1000000) := by
  norm_num [sixNormalE]

theorem sixPortF_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixPortF = true := by
  native_decide

theorem sixPortC_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixPortC = true := by
  native_decide

theorem sixPort_gate : sixPortF.price+sixPortC.price = 4*(903 / 1000) ∧
    sixPortF.intercept+sixPortC.intercept ≤ 4*(88281 / 500000) := by
  norm_num [sixPortF,sixPortC]

theorem sixCapE_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixCapE = true := by
  native_decide

theorem sixCapD_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixCapD = true := by
  native_decide

theorem sixCap_gate : sixCapE.price+(903 / 1000)*sixCapD.price/2 = (903 / 1000)/2 ∧
    sixCapE.intercept+(903 / 1000)*sixCapD.intercept/2 ≤ (1677 / 8000) := by
  norm_num [sixCapE,sixCapD]

theorem sevenNormalE_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sevenNormalE = true := by
  native_decide

theorem sevenNormal_gate : sevenNormalE.intercept ≤ (53501 / 250000) := by
  norm_num [sevenNormalE]

theorem sevenCapE_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sevenCapE = true := by
  native_decide

theorem sevenCapD_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sevenCapD = true := by
  native_decide

theorem sevenCap_gate : sevenCapE.price+(151 / 100)*sevenCapD.price/2 = (151 / 100)/2 ∧
    sevenCapE.intercept+(151 / 100)*sevenCapD.intercept/2 ≤ (48091 / 200000) := by
  norm_num [sevenCapE,sevenCapD]

theorem mixedNormalE_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check mixedNormalE = true := by
  native_decide

theorem mixedNormal_gate : mixedNormalE.intercept ≤ (24171 / 100000) := by
  norm_num [mixedNormalE]

theorem mixedCapE_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check mixedCapE = true := by
  native_decide

theorem mixedCapD_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap mixedCapD = true := by
  native_decide

theorem mixedCap_gate : mixedCapE.price+(3 / 2)*mixedCapD.price/2 = (3 / 2)/2 ∧
    mixedCapE.intercept+(3 / 2)*mixedCapD.intercept/2 ≤ (266489 / 1000000) := by
  norm_num [mixedCapE,mixedCapD]

theorem mixedPortF_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap mixedPortF = true := by
  native_decide

theorem mixedPortC_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap mixedPortC = true := by
  native_decide

theorem mixedPortD_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap mixedPortD = true := by
  native_decide

theorem mixedPort_gate :
    (mixedPortF.price+mixedPortC.price)/4+(3 / 2)*mixedPortD.price/2 = (3 / 2)/2 ∧
    (mixedPortF.intercept+mixedPortC.intercept)/4+(3 / 2)*mixedPortD.intercept/2 ≤ (7783 / 31250) := by
  norm_num [mixedPortF,mixedPortC,mixedPortD]

theorem six_normal_budget : (3*(185507/1000000)+2*(88281/500000)+2*(1677/8000)+(3/2)*(83/2000)+(83/2000)^2/(16*(8/125))+(903/1000)*(7*gapCap-1) : ℚ) < 999/1000 := by
  norm_num [gapCap]

theorem seven_disjoint_budget : (3*(53501/250000)+4*(48091/200000)+2*(21/250)+(151/100)*(6*gapCap-1) : ℚ) < 991/1000 := by
  norm_num [gapCap]

theorem six_disjoint_budget : (3*(24171/100000)+2*(266489/1000000)+2*(31132/125000)+(3/2)*(6*gapCap-1) : ℚ) < 981/1000 := by
  norm_num [gapCap]

end DiskCovering.N23.Lower.Geometry.SharedCapPhaseCheck
