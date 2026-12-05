module

public import DiskCovering.N23.Lower.R1.CappedMixed.SevenNPCommonData
meta import DiskCovering.N23.Lower.R1.CappedMixed.SevenNPCommonData

@[expose] public section

/-! Pure rational gates for the fixed capped scalar supporting lines. -/
namespace DiskCovering.N23.R1.CappedMixed.SevenNPCommonCheck
open CappedScalarSource SevenNPCommonData

theorem normal_checked : CappedScalarSource.check normal normalBound=true := by
  native_decide

theorem endpoint_checked : CappedScalarSource.check endpoint endpointBound=true := by
  native_decide

theorem phase_checked : CappedScalarSource.check phase phaseBound=true := by
  native_decide

end DiskCovering.N23.R1.CappedMixed.SevenNPCommonCheck
