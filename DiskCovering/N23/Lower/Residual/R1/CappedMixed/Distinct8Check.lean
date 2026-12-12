module

public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Distinct8Data
meta import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Distinct8Data

@[expose] public section

/-! Pure rational gates for the fixed capped scalar supporting lines. -/
namespace DiskCovering.N23.Lower.Residual.R1.CappedMixed.Distinct8Check
open DiskCovering.N23.Lower.Residual.R1.CappedScalarSource DiskCovering.N23.Lower.Residual.R1.CappedMixed.Distinct8Data

theorem N0_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check N0 N0Bound=true := by
  native_decide

theorem N1_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check N1 N1Bound=true := by
  native_decide

theorem N2_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check N2 N2Bound=true := by
  native_decide

theorem budget0_0 : (8*N0Bound+(-429648374179 / 750000000000) : ℚ) < (1999 / 2000) := by
  norm_num [N0Bound,N1Bound,N2Bound]

theorem budget1_0 : (7*N0Bound+1*N1Bound+(-44752597131 / 62500000000) : ℚ) < (1999 / 2000) := by
  norm_num [N0Bound,N1Bound,N2Bound]

theorem budget2_0 : (6*N0Bound+2*N2Bound+(-29127597131 / 50000000000) : ℚ) < (1999 / 2000) := by
  norm_num [N0Bound,N1Bound,N2Bound]

end DiskCovering.N23.Lower.Residual.R1.CappedMixed.Distinct8Check
