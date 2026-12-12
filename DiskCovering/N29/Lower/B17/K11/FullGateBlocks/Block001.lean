module

public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block024
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block025
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block026
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block027

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block001
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch chartBranch_split scheduled)

theorem checked : chartBranch scheduled .ordinary false false [false, true] = true :=
  chartBranch_split (path := [false, true])
    (chartBranch_split (path := [false, true, false]) Block024.checked Block025.checked)
    (chartBranch_split (path := [false, true, true]) Block026.checked Block027.checked)

end DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block001
