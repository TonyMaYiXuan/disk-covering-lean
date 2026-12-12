module

public import DiskCovering.N23.Lower.Geometry.SixTwoLongData
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate
meta import DiskCovering.N23.Lower.Geometry.NormalAnchorSource
meta import DiskCovering.N23.Lower.Geometry.SixTwoLongData
meta import DiskCovering.N23.Root.Constants

@[expose] public section

/-! Exact finite point, derivative and budget gates. -/
namespace DiskCovering.N23.Lower.Geometry.SixTwoLongCheck
open Root (gapCap upperRadiusQ)
open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.SixTwoLongData

theorem insideNE_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check insideNE = true := by
  native_decide

theorem outsideNE_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check outsideNE = true := by
  native_decide

theorem insidePF_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap insidePF = true := by
  native_decide

theorem insidePC_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap insidePC = true := by
  native_decide

theorem outsidePF_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap outsidePF = true := by
  native_decide

theorem outsidePC_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap outsidePC = true := by
  native_decide

theorem fanNN_checked : DiskCovering.N23.Lower.Geometry.FanTangent.check fanNN = true := by
  native_decide

theorem fanPP_checked : DiskCovering.N23.Lower.Geometry.FanTangent.check fanPP = true := by
  native_decide

theorem normalAnchor_checked : DiskCovering.N23.Lower.Geometry.NormalAnchor.check normalAnchor = true := by
  native_decide

theorem endpoint_checked : Energy.SupportCapacity.TangentCertificate.checkSinPi (27/250) endpointSin = true := by
  native_decide

theorem endpoint_gate : endpointSin.hi < (1/3 : ℚ) := by
  norm_num [endpointSin]

theorem coefficient_gates :
    (1-(1727 / 10000))*insideNE.price = (13567 / 20000) ∧
    (1-(1727 / 10000))*insideNE.intercept ≤ insideNBound ∧
    ((1-(44271 / 50000))*insidePF.price+insidePC.price)/4 = (13567 / 20000) ∧
    ((1-(44271 / 50000))*insidePF.intercept+insidePC.intercept)/4 ≤ insidePBound ∧
    outsideNE.intercept ≤ outsideNBound ∧
    (outsidePF.price+outsidePC.price)/4 = (186093 / 100000) ∧
    (outsidePF.intercept+outsidePC.intercept)/4 ≤ outsidePBound ∧
    (1-(1727 / 10000))*(64143 / 1000000)+(1727 / 10000)*normalAnchor.gammaUpper ≤ (16367 / 200000) := by
  norm_num [insideNE,insidePF,insidePC,outsideNE,outsidePF,outsidePC,
    normalAnchor,insideNBound,insidePBound,outsideNBound,outsidePBound]

def baseline : ℚ := (59129 / 50000)*(2*gapCap-1)+(13567 / 20000)*(6*gapCap-1)+(16367 / 200000)+
  2*(16367 / 200000)^2/(((96 / 5))*((8 / 125)))

theorem nn_budget : 4*insideNBound+2*fanNNBound+4*outsidePBound+baseline < (4997/5000 : ℚ) := by
  norm_num [insideNBound,fanNNBound,outsidePBound,baseline,gapCap]

theorem pp_budget : 4*insidePBound+2*fanPPBound+4*outsideNBound+baseline < (4997/5000 : ℚ) := by
  norm_num [insidePBound,fanPPBound,outsideNBound,baseline,gapCap]

theorem endpoint_extra : 2*((16367 / 200000) : ℚ)^2/(96 / 5)*
    (1/(27 / 500)-1/(8 / 125)) < 1/250 := by
  norm_num

end DiskCovering.N23.Lower.Geometry.SixTwoLongCheck
