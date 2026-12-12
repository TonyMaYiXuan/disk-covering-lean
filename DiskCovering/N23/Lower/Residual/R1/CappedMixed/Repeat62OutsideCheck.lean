module

public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat62OutsideData
meta import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat62OutsideData

@[expose] public section

/-! Pure rational gates for the fixed capped scalar supporting lines. -/
namespace DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat62OutsideCheck
open DiskCovering.N23.Lower.Residual.R1.CappedScalarSource DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat62OutsideData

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

theorem N2_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check N2 N2Bound=true := by
  native_decide

theorem far2_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check far2 far2Bound=true := by
  native_decide

theorem budget0 : (4*N0Bound+2*far0Bound+1*shared0Bound+(-20943991423 / 25000000000) : ℚ) < (4999 / 5000) := by
  norm_num [N0Bound,far0Bound,shared0Bound,N1Bound,far1Bound,N2Bound,far2Bound]

theorem budget11 : (1*N1Bound+3*N0Bound+2*far0Bound+1*shared0Bound+(-20118991423 / 20000000000) : ℚ) < (4999 / 5000) := by
  norm_num [N0Bound,far0Bound,shared0Bound,N1Bound,far1Bound,N2Bound,far2Bound]

theorem budget12 : (4*N0Bound+1*far1Bound+1*far0Bound+1*shared0Bound+(-20118991423 / 20000000000) : ℚ) < (4999 / 5000) := by
  norm_num [N0Bound,far0Bound,shared0Bound,N1Bound,far1Bound,N2Bound,far2Bound]

theorem budget23 : (2*N2Bound+2*N0Bound+2*far0Bound+1*shared0Bound+(-42456974269 / 50000000000) : ℚ) < (4999 / 5000) := by
  norm_num [N0Bound,far0Bound,shared0Bound,N1Bound,far1Bound,N2Bound,far2Bound]

theorem budget24 : (1*N2Bound+3*N0Bound+1*far2Bound+1*far0Bound+1*shared0Bound+(-42456974269 / 50000000000) : ℚ) < (4999 / 5000) := by
  norm_num [N0Bound,far0Bound,shared0Bound,N1Bound,far1Bound,N2Bound,far2Bound]

theorem budget25 : (4*N0Bound+2*far2Bound+1*shared0Bound+(-42456974269 / 50000000000) : ℚ) < (4999 / 5000) := by
  norm_num [N0Bound,far0Bound,shared0Bound,N1Bound,far1Bound,N2Bound,far2Bound]

end DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat62OutsideCheck
