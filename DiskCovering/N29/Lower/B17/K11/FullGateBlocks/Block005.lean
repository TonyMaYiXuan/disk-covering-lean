module

public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block032
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block033
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block034
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block035

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block005
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch chartBranch_split scheduled)

theorem checked : chartBranch scheduled .ordinary true true [false, true] = true :=
  chartBranch_split (path := [false, true])
    (chartBranch_split (path := [false, true, false]) Block032.checked Block033.checked)
    (chartBranch_split (path := [false, true, true]) Block034.checked Block035.checked)

end DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block005
