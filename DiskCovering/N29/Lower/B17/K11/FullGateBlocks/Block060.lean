module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block060
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

theorem checked : chartBranch scheduled .ordinary true true [true, true, false, true, true, false, false, false, false] = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block060
