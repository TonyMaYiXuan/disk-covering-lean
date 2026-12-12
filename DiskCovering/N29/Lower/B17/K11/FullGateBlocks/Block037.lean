module

public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block048
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block049
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block050
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block051

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block037
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch chartBranch_split scheduled)

theorem checked : chartBranch scheduled .ordinary true true [true, true, false, true] = true :=
  chartBranch_split (path := [true, true, false, true])
    (chartBranch_split (path := [true, true, false, true, false]) Block048.checked Block049.checked)
    (chartBranch_split (path := [true, true, false, true, true]) Block050.checked Block051.checked)

end DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block037
