module

public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat61OutsideData
meta import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat61OutsideData

@[expose] public section

/-! Pure rational gates for the fixed capped scalar supporting lines. -/
namespace DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat61OutsideCheck
open DiskCovering.N23.Lower.Residual.R1.CappedScalarSource DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat61OutsideData

theorem N0_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check N0 N0Bound=true := by
  native_decide

theorem P0_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check P0 P0Bound=true := by
  native_decide

theorem far0_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check far0 far0Bound=true := by
  native_decide

theorem shared0_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check shared0 shared0Bound=true := by
  native_decide

theorem N1_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check N1 N1Bound=true := by
  native_decide

theorem P1_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check P1 P1Bound=true := by
  native_decide

theorem far1_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check far1 far1Bound=true := by
  native_decide

theorem N2_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check N2 N2Bound=true := by
  native_decide

theorem P2_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check P2 P2Bound=true := by
  native_decide

theorem far2_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check far2 far2Bound=true := by
  native_decide

theorem budget0 : (3*N0Bound+2*P0Bound+1*far0Bound+1*shared0Bound+(-1918768571 / 2343750000) : ℚ) < (4999 / 5000) := by
  norm_num [N0Bound,P0Bound,far0Bound,shared0Bound,N1Bound,P1Bound,far1Bound,N2Bound,P2Bound,far2Bound]

theorem budget11 : (1*N1Bound+2*N0Bound+2*P0Bound+1*far0Bound+1*shared0Bound+(-597922857 / 625000000) : ℚ) < (4999 / 5000) := by
  norm_num [N0Bound,P0Bound,far0Bound,shared0Bound,N1Bound,P1Bound,far1Bound,N2Bound,P2Bound,far2Bound]

theorem budget12 : (3*N0Bound+1*P1Bound+1*P0Bound+1*far0Bound+1*shared0Bound+(-597922857 / 625000000) : ℚ) < (4999 / 5000) := by
  norm_num [N0Bound,P0Bound,far0Bound,shared0Bound,N1Bound,P1Bound,far1Bound,N2Bound,P2Bound,far2Bound]

theorem budget13 : (3*N0Bound+2*P0Bound+1*far1Bound+1*shared0Bound+(-597922857 / 625000000) : ℚ) < (4999 / 5000) := by
  norm_num [N0Bound,P0Bound,far0Bound,shared0Bound,N1Bound,P1Bound,far1Bound,N2Bound,P2Bound,far2Bound]

theorem budget24 : (2*N2Bound+1*N0Bound+2*P0Bound+1*far0Bound+1*shared0Bound+(-1293768571 / 1562500000) : ℚ) < (4999 / 5000) := by
  norm_num [N0Bound,P0Bound,far0Bound,shared0Bound,N1Bound,P1Bound,far1Bound,N2Bound,P2Bound,far2Bound]

theorem budget25 : (1*N2Bound+2*N0Bound+1*P2Bound+1*P0Bound+1*far0Bound+1*shared0Bound+(-1293768571 / 1562500000) : ℚ) < (4999 / 5000) := by
  norm_num [N0Bound,P0Bound,far0Bound,shared0Bound,N1Bound,P1Bound,far1Bound,N2Bound,P2Bound,far2Bound]

theorem budget26 : (1*N2Bound+2*N0Bound+2*P0Bound+1*far2Bound+1*shared0Bound+(-1293768571 / 1562500000) : ℚ) < (4999 / 5000) := by
  norm_num [N0Bound,P0Bound,far0Bound,shared0Bound,N1Bound,P1Bound,far1Bound,N2Bound,P2Bound,far2Bound]

theorem budget27 : (3*N0Bound+2*P2Bound+1*far0Bound+1*shared0Bound+(-1293768571 / 1562500000) : ℚ) < (4999 / 5000) := by
  norm_num [N0Bound,P0Bound,far0Bound,shared0Bound,N1Bound,P1Bound,far1Bound,N2Bound,P2Bound,far2Bound]

theorem budget28 : (3*N0Bound+1*P2Bound+1*P0Bound+1*far2Bound+1*shared0Bound+(-1293768571 / 1562500000) : ℚ) < (4999 / 5000) := by
  norm_num [N0Bound,P0Bound,far0Bound,shared0Bound,N1Bound,P1Bound,far1Bound,N2Bound,P2Bound,far2Bound]

end DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat61OutsideCheck
