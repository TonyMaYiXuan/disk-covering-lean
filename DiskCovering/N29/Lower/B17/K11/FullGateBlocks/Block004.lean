module

public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block028
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block029
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block030
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block031

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block004
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch chartBranch_split scheduled)

theorem checked : chartBranch scheduled .ordinary true true [false, false] = true :=
  chartBranch_split (path := [false, false])
    (chartBranch_split (path := [false, false, false]) Block028.checked Block029.checked)
    (chartBranch_split (path := [false, false, true]) Block030.checked Block031.checked)

end DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block004
