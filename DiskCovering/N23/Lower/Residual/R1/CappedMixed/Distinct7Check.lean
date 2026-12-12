module

public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Distinct7Data
meta import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Distinct7Data

@[expose] public section

/-! Pure rational gates for the fixed capped scalar supporting lines. -/
namespace DiskCovering.N23.Lower.Residual.R1.CappedMixed.Distinct7Check
open Root (gapCap)
open DiskCovering.N23.Lower.Residual.R1.CappedScalarSource DiskCovering.N23.Lower.Residual.R1.CappedMixed.Distinct7Data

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

theorem P2small_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check P2small P2smallBound=true := by
  native_decide

theorem P2large_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.checkOn P2large (3 / 50) gapCap P2largeBound=true := by
  native_decide

theorem budget0_0 : (6*N0Bound+2*P0Bound+(-71694362843 / 100000000000) : ℚ) < (1999 / 2000) := by
  norm_num [N0Bound,P0Bound,N1Bound,P1Bound,N2Bound,P2Bound,P2smallBound,P2largeBound]

theorem budget1_0 : (5*N0Bound+2*P0Bound+1*N1Bound+(-21481454281 / 25000000000) : ℚ) < (1999 / 2000) := by
  norm_num [N0Bound,P0Bound,N1Bound,P1Bound,N2Bound,P2Bound,P2smallBound,P2largeBound]

theorem budget1_1 : (6*N0Bound+1*P0Bound+1*P1Bound+(-21481454281 / 25000000000) : ℚ) < (1999 / 2000) := by
  norm_num [N0Bound,P0Bound,N1Bound,P1Bound,N2Bound,P2Bound,P2smallBound,P2largeBound]

theorem budget2_0 : (4*N0Bound+2*P0Bound+2*N2Bound+(-14531454281 / 20000000000) : ℚ) < (1999 / 2000) := by
  norm_num [N0Bound,P0Bound,N1Bound,P1Bound,N2Bound,P2Bound,P2smallBound,P2largeBound]

theorem budget2_1 : (5*N0Bound+1*P0Bound+1*N2Bound+1*P2Bound+(-14531454281 / 20000000000) : ℚ) < (1999 / 2000) := by
  norm_num [N0Bound,P0Bound,N1Bound,P1Bound,N2Bound,P2Bound,P2smallBound,P2largeBound]

theorem budget2_2_small : (6*N0Bound+2*P2smallBound+(-14531454281 / 20000000000) : ℚ) < (1999 / 2000) := by
  norm_num [N0Bound,P0Bound,N1Bound,P1Bound,N2Bound,P2Bound,P2smallBound,P2largeBound]

theorem budget2_2_large : (6*N0Bound+1*P2Bound+1*P2largeBound+(-14531454281 / 20000000000) : ℚ) < (1999 / 2000) := by
  norm_num [N0Bound,P0Bound,N1Bound,P1Bound,N2Bound,P2Bound,P2smallBound,P2largeBound]

end DiskCovering.N23.Lower.Residual.R1.CappedMixed.Distinct7Check
