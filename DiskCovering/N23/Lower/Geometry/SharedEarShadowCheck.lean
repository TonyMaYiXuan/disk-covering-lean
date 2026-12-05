module

public import DiskCovering.N23.Lower.Geometry.SharedEarShadowData
meta import DiskCovering.N23.Lower.Geometry.SharedEarShadowData
meta import DiskCovering.N23.Root.Constants

@[expose] public section

/-! Exact finite gates, independent of the new continuous proofs. -/
namespace DiskCovering.N23.Geometry.SharedEarShadowCheck
open SupportCapacity.TangentCertificate SharedEarShadowData

theorem normal_checked : check upperRadiusQ gapCap normal = true := by
  native_decide

theorem portNormal_checked : check upperRadiusQ gapCap portNormal = true := by
  native_decide

theorem portWide_checked : check upperRadiusQ gapCap portWide = true := by
  native_decide

end DiskCovering.N23.Geometry.SharedEarShadowCheck
