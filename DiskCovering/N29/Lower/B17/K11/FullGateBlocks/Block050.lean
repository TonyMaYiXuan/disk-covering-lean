module

public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block054
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block055

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block050
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch chartBranch_split scheduled)

theorem checked : chartBranch scheduled .ordinary true true [true, true, false, true, true, false] = true :=
  chartBranch_split (path := [true, true, false, true, true, false]) Block054.checked Block055.checked

end DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block050
