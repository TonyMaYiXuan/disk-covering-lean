module

public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat71SharedData
meta import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat71SharedData

@[expose] public section

/-! Pure rational gates for the fixed capped scalar supporting lines. -/
namespace DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat71SharedCheck
open DiskCovering.N23.Lower.Residual.R1.CappedScalarSource DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat71SharedData

theorem N0_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check N0 N0Bound=true := by
  native_decide

theorem far0_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check far0 far0Bound=true := by
  native_decide

theorem shared1_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check shared1 shared1Bound=true := by
  native_decide

theorem budget10 : (5*N0Bound+1*far0Bound+1*shared1Bound+(-39960059989 / 50000000000) : ℚ) < (4999 / 5000) := by
  norm_num [N0Bound,far0Bound,shared1Bound]

end DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat71SharedCheck
