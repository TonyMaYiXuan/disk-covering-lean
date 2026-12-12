module

public import DiskCovering.N29.Lower.B16.Sole.FanSweep
meta import DiskCovering.N29.Lower.B16.Sole.FanSweep

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem provider_run : entireCurve .provider=true := by native_decide
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving
