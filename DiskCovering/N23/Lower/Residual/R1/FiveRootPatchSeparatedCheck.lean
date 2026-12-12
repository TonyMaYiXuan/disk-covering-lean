module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPatchSeparatedData
meta import DiskCovering.N23.Lower.Residual.R1.FiveRootPatchSeparatedData

@[expose] public section

/-! Independent small rational checks for the supplied radius cut. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPatchSeparatedCheck
open Root (gapCap upperRadiusQ)
open Energy.SupportCapacity.TangentCertificate DiskCovering.N23.Lower.Residual.R1.FiveRootPatchSeparatedData

theorem normal_checked : check upperRadiusQ gapCap normal = true := by
  native_decide

theorem portNormal_checked : check upperRadiusQ gapCap portNormal = true := by
  native_decide

theorem portWide_checked : check upperRadiusQ gapCap portWide = true := by
  native_decide

theorem farNormal_checked : check upperRadiusQ gapCap farNormal = true := by
  native_decide

theorem merged_checked : check upperRadiusQ gapCap merged = true := by
  native_decide

theorem special_checked : Geometry.SharedEarJointCertificate.check special = true := by
  native_decide

theorem budget_checked :
    2*normal.intercept+2*portCeiling+pairCeiling-price*(1-7*gapCap) < 995/1000 := by
  decide +kernel

end DiskCovering.N23.Lower.Residual.R1.FiveRootPatchSeparatedCheck
