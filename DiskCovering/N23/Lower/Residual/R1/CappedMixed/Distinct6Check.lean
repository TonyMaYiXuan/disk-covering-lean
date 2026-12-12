module

public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Distinct6Data
meta import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Distinct6Data

@[expose] public section

/-! Pure rational gates for the fixed capped scalar supporting lines. -/
namespace DiskCovering.N23.Lower.Residual.R1.CappedMixed.Distinct6Check
open DiskCovering.N23.Lower.Residual.R1.CappedScalarSource DiskCovering.N23.Lower.Residual.R1.CappedMixed.Distinct6Data

theorem N0_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check N0 N0Bound=true := by
  native_decide

theorem P0_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check P0 P0Bound=true := by
  native_decide

theorem N1_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check N1 N1Bound=true := by
  native_decide

theorem P1_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check P1 P1Bound=true := by
  native_decide

theorem N2_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check N2 N2Bound=true := by
  native_decide

theorem P2_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check P2 P2Bound=true := by
  native_decide

theorem budget0_0 : (4*N0Bound+4*P0Bound+(-7381305713 / 9375000000) : ℚ) < (491 / 500) := by
  norm_num [N0Bound,P0Bound,N1Bound,P1Bound,N2Bound,P2Bound]

theorem budget1_0 : (3*N0Bound+4*P0Bound+1*N1Bound+(-722922857 / 781250000) : ℚ) < (491 / 500) := by
  norm_num [N0Bound,P0Bound,N1Bound,P1Bound,N2Bound,P2Bound]

theorem budget1_1 : (4*N0Bound+3*P0Bound+1*P1Bound+(-722922857 / 781250000) : ℚ) < (491 / 500) := by
  norm_num [N0Bound,P0Bound,N1Bound,P1Bound,N2Bound,P2Bound]

theorem budget2_0 : (2*N0Bound+4*P0Bound+2*N2Bound+(-497922857 / 625000000) : ℚ) < (491 / 500) := by
  norm_num [N0Bound,P0Bound,N1Bound,P1Bound,N2Bound,P2Bound]

theorem budget2_1 : (3*N0Bound+3*P0Bound+1*N2Bound+1*P2Bound+(-497922857 / 625000000) : ℚ) < (491 / 500) := by
  norm_num [N0Bound,P0Bound,N1Bound,P1Bound,N2Bound,P2Bound]

theorem budget2_2 : (4*N0Bound+2*P0Bound+2*P2Bound+(-497922857 / 625000000) : ℚ) < (491 / 500) := by
  norm_num [N0Bound,P0Bound,N1Bound,P1Bound,N2Bound,P2Bound]

end DiskCovering.N23.Lower.Residual.R1.CappedMixed.Distinct6Check
