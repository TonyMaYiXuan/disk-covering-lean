module

public import DiskCovering.N23.Lower.Geometry.SharedEarPhaseData
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate
meta import DiskCovering.N23.Lower.Geometry.SharedEarPhaseData

@[expose] public section

/-! Exact finite gates for the two phase-loss constants. -/
namespace DiskCovering.N23.Geometry.SharedEarPhaseCheck
open DiskCovering.Interval SupportCapacity.TangentCertificate SharedEarPhaseData

theorem normalFloor_checked : checkSinPi (14 / 125) normalFloor = true := by
  native_decide

theorem normalFloor_comparison : normalFloor.hi < (8 / 23) := by
  norm_num [normalFloor]

theorem normalCeiling_checked : checkSinPi (1131 / 10000) normalCeiling = true := by
  native_decide

theorem normalCeiling_comparison : (8 / 23) < normalCeiling.lo := by
  norm_num [normalCeiling]

theorem wideFloor_checked : checkSinPi (153 / 625) wideFloor = true := by
  native_decide

theorem wideFloor_comparison : wideFloor.hi < (16 / 23) := by
  norm_num [wideFloor]

end DiskCovering.N23.Geometry.SharedEarPhaseCheck
