module

public import DiskCovering.N29.Lower.B15.StripPhysical
meta import DiskCovering.N29.Lower.B15.StripPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenStrip
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem matrix_checked : Exact.Matrix.RationalLDL.check matrix=true := by native_decide
end DiskCovering.N29.Lower.B15.Classification.FifteenStrip
