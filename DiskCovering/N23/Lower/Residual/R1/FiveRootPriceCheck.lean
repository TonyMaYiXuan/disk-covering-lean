module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPriceData
meta import DiskCovering.N23.Lower.Residual.R1.FiveRootPriceData

@[expose] public section

/-! Exact finite tangent gates, separated from the continuous consumers. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPriceCheck
open Root (gapCap upperRadiusQ)
open Energy.SupportCapacity.TangentCertificate DiskCovering.N23.Lower.Residual.R1.FiveRootPriceData

theorem normal_checked : check upperRadiusQ gapCap normal = true := by
  native_decide

theorem portNormal_checked : check upperRadiusQ gapCap portNormal = true := by
  native_decide

theorem portWide_checked : check upperRadiusQ gapCap portWide = true := by
  native_decide

end DiskCovering.N23.Lower.Residual.R1.FiveRootPriceCheck
