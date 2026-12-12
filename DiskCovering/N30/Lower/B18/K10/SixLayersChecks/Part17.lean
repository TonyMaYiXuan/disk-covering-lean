module

public import DiskCovering.N30.Lower.B18.K10.Chambers
meta import DiskCovering.N30.Lower.B18.K10.Chambers

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part17

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem checked :
    DiskCovering.N30.Lower.B18.K10.B18Actual.TenChambers.completeFastScanSlice 3 4 true 74 76 = true := by
  native_decide

end DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part17
