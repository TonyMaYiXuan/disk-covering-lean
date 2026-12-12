module

public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.SevenNPCommonData
meta import DiskCovering.N23.Lower.Residual.R1.CappedMixed.SevenNPCommonData

@[expose] public section

/-! Pure rational gates for the fixed capped scalar supporting lines. -/
namespace DiskCovering.N23.Lower.Residual.R1.CappedMixed.SevenNPCommonCheck
open DiskCovering.N23.Lower.Residual.R1.CappedScalarSource DiskCovering.N23.Lower.Residual.R1.CappedMixed.SevenNPCommonData

theorem normal_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check normal normalBound=true := by
  native_decide

theorem endpoint_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check endpoint endpointBound=true := by
  native_decide

theorem phase_checked : DiskCovering.N23.Lower.Residual.R1.CappedScalarSource.check phase phaseBound=true := by
  native_decide

end DiskCovering.N23.Lower.Residual.R1.CappedMixed.SevenNPCommonCheck
