module

public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block040
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block041
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block042
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block043

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block029
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch chartBranch_split scheduled)

theorem checked : chartBranch scheduled .ordinary true true [false, false, false, true] = true :=
  chartBranch_split (path := [false, false, false, true])
    (chartBranch_split (path := [false, false, false, true, false]) Block040.checked Block041.checked)
    (chartBranch_split (path := [false, false, false, true, true]) Block042.checked Block043.checked)

end DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block029
