module

public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block052
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block053

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block042
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch chartBranch_split scheduled)

theorem checked : chartBranch scheduled .ordinary true true [false, false, false, true, true, false] = true :=
  chartBranch_split (path := [false, false, false, true, true, false]) Block052.checked Block053.checked

end DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block042
