module

public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block044
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block045
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block046
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block047

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block034
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch chartBranch_split scheduled)

theorem checked : chartBranch scheduled .ordinary true true [false, true, true, false] = true :=
  chartBranch_split (path := [false, true, true, false])
    (chartBranch_split (path := [false, true, true, false, false]) Block044.checked Block045.checked)
    (chartBranch_split (path := [false, true, true, false, true]) Block046.checked Block047.checked)

end DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block034
