module

public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block056
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block057
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block058
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block059

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block053
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch chartBranch_split scheduled)

theorem checked : chartBranch scheduled .ordinary true true [false, false, false, true, true, false, true] = true :=
  chartBranch_split (path := [false, false, false, true, true, false, true])
    (chartBranch_split (path := [false, false, false, true, true, false, true, false]) Block056.checked Block057.checked)
    (chartBranch_split (path := [false, false, false, true, true, false, true, true]) Block058.checked Block059.checked)

end DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block053
