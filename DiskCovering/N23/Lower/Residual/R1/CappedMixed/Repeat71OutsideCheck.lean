module

public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat71OutsideData
meta import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat71OutsideData

@[expose] public section

/-! Pure rational gates for the fixed capped scalar supporting lines. -/
namespace DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat71OutsideCheck
open DiskCovering.N23.Lower.Residual.R1.CappedScalarSource DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat71OutsideData

theorem N0_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check N0 N0Bound=true := by
  native_decide

theorem far0_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check far0 far0Bound=true := by
  native_decide

theorem shared0_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check shared0 shared0Bound=true := by
  native_decide

theorem N1_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check N1 N1Bound=true := by
  native_decide

theorem far1_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check far1 far1Bound=true := by
  native_decide

theorem budget0 : (5*N0Bound+1*far0Bound+1*shared0Bound+(-122057791393 / 187500000000) : ℚ) < (4999 / 5000) := by
  norm_num [N0Bound,far0Bound,shared0Bound,N1Bound,far1Bound]

theorem budget11 : (1*N1Bound+4*N0Bound+1*far0Bound+1*shared0Bound+(-39707597131 / 50000000000) : ℚ) < (4999 / 5000) := by
  norm_num [N0Bound,far0Bound,shared0Bound,N1Bound,far1Bound]

theorem budget12 : (5*N0Bound+1*far1Bound+1*shared0Bound+(-39707597131 / 50000000000) : ℚ) < (4999 / 5000) := by
  norm_num [N0Bound,far0Bound,shared0Bound,N1Bound,far1Bound]

end DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat71OutsideCheck
