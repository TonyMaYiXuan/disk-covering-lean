module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionData
meta import DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionData

@[expose] public section

/-! Fixed rational gates, separated from the joint concavity proof. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionCheck
open Root (gapCap upperRadiusQ)
open Energy.SupportCapacity.TangentCertificate DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionData

theorem normal_checked : check upperRadiusQ gapCap normal = true := by
  native_decide

theorem portNormal_checked : check upperRadiusQ gapCap portNormal = true := by
  native_decide

theorem portWide_checked : check upperRadiusQ gapCap portWide = true := by
  native_decide

theorem nearNormal_checked : check upperRadiusQ gapCap nearNormal = true := by
  native_decide

theorem merged_checked : check upperRadiusQ gapCap merged = true := by
  native_decide

theorem farNormal_checked : check upperRadiusQ gapCap farNormal = true := by
  native_decide

theorem common_checked : Geometry.SharedEarJointCertificate.check common = true := by
  native_decide

theorem prices_checked :
    normal.price=price ∧ portNormal.price+portWide.price=4*price ∧
    nearNormal.price+merged.price+common.priceLeft=2*price ∧
    2*common.priceRight+farNormal.price=4*price := by
  decide +kernel

theorem budget_checked :
    normal.intercept+4*portCeiling+pairCeiling-price*(1-7*gapCap) < 999/1000 := by
  decide +kernel

end DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionCheck
