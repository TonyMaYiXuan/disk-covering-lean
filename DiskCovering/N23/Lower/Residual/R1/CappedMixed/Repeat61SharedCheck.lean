module

public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat61SharedData
meta import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat61SharedData

@[expose] public section

/-! Pure rational gates for the fixed capped scalar supporting lines. -/
namespace DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat61SharedCheck
open DiskCovering.N23.Lower.Residual.R1.CappedScalarSource DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat61SharedData

theorem N0_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check N0 N0Bound=true := by
  native_decide

theorem P0_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check P0 P0Bound=true := by
  native_decide

theorem far0_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check far0 far0Bound=true := by
  native_decide

theorem shared1_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check shared1 shared1Bound=true := by
  native_decide

theorem N2_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check N2 N2Bound=true := by
  native_decide

theorem shared2_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check shared2 shared2Bound=true := by
  native_decide

theorem P2_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check P2 P2Bound=true := by
  native_decide

theorem far2_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check far2 far2Bound=true := by
  native_decide

theorem budget10 : (3*N0Bound+2*P0Bound+1*far0Bound+1*shared1Bound+(-597922857 / 625000000) : ℚ) < (4999 / 5000) := by
  norm_num [N0Bound,P0Bound,far0Bound,shared1Bound,N2Bound,shared2Bound,P2Bound,far2Bound]

theorem budget21 : (1*N2Bound+2*N0Bound+2*P0Bound+1*far0Bound+1*shared2Bound+(-1293768571 / 1562500000) : ℚ) < (4999 / 5000) := by
  norm_num [N0Bound,P0Bound,far0Bound,shared1Bound,N2Bound,shared2Bound,P2Bound,far2Bound]

theorem budget22 : (3*N0Bound+1*P2Bound+1*P0Bound+1*far0Bound+1*shared2Bound+(-1293768571 / 1562500000) : ℚ) < (4999 / 5000) := by
  norm_num [N0Bound,P0Bound,far0Bound,shared1Bound,N2Bound,shared2Bound,P2Bound,far2Bound]

theorem budget23 : (3*N0Bound+2*P0Bound+1*far2Bound+1*shared2Bound+(-1293768571 / 1562500000) : ℚ) < (4999 / 5000) := by
  norm_num [N0Bound,P0Bound,far0Bound,shared1Bound,N2Bound,shared2Bound,P2Bound,far2Bound]

end DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat61SharedCheck
