module

public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block036
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block037
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block038
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block039

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block007
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch chartBranch_split scheduled)

theorem checked : chartBranch scheduled .ordinary true true [true, true] = true :=
  chartBranch_split (path := [true, true])
    (chartBranch_split (path := [true, true, false]) Block036.checked Block037.checked)
    (chartBranch_split (path := [true, true, true]) Block038.checked Block039.checked)

end DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block007
