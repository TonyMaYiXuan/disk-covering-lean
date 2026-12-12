module

public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block060
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block061
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block062
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block063

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block054
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch chartBranch_split scheduled)

theorem checked : chartBranch scheduled .ordinary true true [true, true, false, true, true, false, false] = true :=
  chartBranch_split (path := [true, true, false, true, true, false, false])
    (chartBranch_split (path := [true, true, false, true, true, false, false, false]) Block060.checked Block061.checked)
    (chartBranch_split (path := [true, true, false, true, true, false, false, true]) Block062.checked Block063.checked)

end DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block054
