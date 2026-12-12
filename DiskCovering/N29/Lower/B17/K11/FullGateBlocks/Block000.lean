module

public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block020
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block021
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block022
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block023

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block000
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch chartBranch_split scheduled)

theorem checked : chartBranch scheduled .ordinary false false [false, false] = true :=
  chartBranch_split (path := [false, false])
    (chartBranch_split (path := [false, false, false]) Block020.checked Block021.checked)
    (chartBranch_split (path := [false, false, true]) Block022.checked Block023.checked)

end DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block000
