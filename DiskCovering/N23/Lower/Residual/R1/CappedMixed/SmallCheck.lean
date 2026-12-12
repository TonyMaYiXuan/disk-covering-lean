module

public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.SmallData
meta import DiskCovering.N23.Lower.Residual.R1.CappedMixed.SmallData

@[expose] public section

/-! Pure rational gates for the supplied small-endpoint split. -/
namespace DiskCovering.N23.Lower.Residual.R1.CappedMixed.SmallCheck
open Root (gapCap upperRadiusQ)
open Energy.SupportCapacity.TangentCertificate DiskCovering.N23.Lower.Residual.R1.CappedMixed.SmallData

theorem point_checked : check upperRadiusQ gapCap point=true := by
  native_decide

theorem radial_gate : (radial upperRadiusQ point).hi < (10/3 : ℚ) := by
  decide +kernel

theorem normal_checked : checkSinPi (1411/10000) normalSin=true := by
  native_decide

theorem wide_checked : checkSinPi (327/1000) wideSin=true := by
  native_decide

theorem normal_gate : (3/7 : ℚ) ≤ normalSin.lo := by
  decide +kernel

theorem wide_gate : wideSin.hi ≤ (6/7 : ℚ) := by
  decide +kernel

end DiskCovering.N23.Lower.Residual.R1.CappedMixed.SmallCheck
