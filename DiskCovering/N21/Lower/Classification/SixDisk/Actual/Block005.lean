module

public import DiskCovering.N21.Lower.Classification.SixDisk.Checks
meta import DiskCovering.N21.Lower.Classification.SixDisk.Checks

@[expose] public section

namespace DiskCovering.N21.Lower.Classification.SixDisk.Actual

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5_check : DiskCovering.N21.Lower.Classification.SixDisk.Checks.blockCheck 5 = true := by
  native_decide

end DiskCovering.N21.Lower.Classification.SixDisk.Actual
