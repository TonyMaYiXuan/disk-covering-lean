module

public import DiskCovering.N21.Lower.Residual.B13WheelChecks
meta import DiskCovering.N21.Lower.Residual.B13WheelChecks

@[expose] public section

namespace DiskCovering.N21.Lower.Residual.B13WheelExclusion.Coefficients
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coefficientsBlock6_checked : coefficientsBlock 6 = true := by native_decide
end DiskCovering.N21.Lower.Residual.B13WheelExclusion.Coefficients
