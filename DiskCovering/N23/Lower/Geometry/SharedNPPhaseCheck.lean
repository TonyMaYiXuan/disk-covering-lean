module

public import DiskCovering.N23.Lower.Geometry.SharedNPPhaseData
meta import DiskCovering.N23.Lower.Geometry.SharedNPPhaseData

@[expose] public section

namespace DiskCovering.N23.Lower.Geometry.SharedNPPhaseCheck
open Energy.SupportCapacity.TangentCertificate DiskCovering.N23.Lower.Geometry.SharedNPPhaseData

theorem loss_sine_checked : checkSinPi (21/100) lossSine=true := by native_decide
theorem loss_sine_gate : lossSine.hi < (60/97 : ℚ) := by decide +kernel

end DiskCovering.N23.Lower.Geometry.SharedNPPhaseCheck
