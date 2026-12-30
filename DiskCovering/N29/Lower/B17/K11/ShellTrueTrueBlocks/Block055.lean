module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block055
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "0010010101101010", "1011000001001000", "10000100100100110", "101100010111100",
  "1000000100011010", "10000101101000000", "1011111001101110", "1001000101100100",
  "1000010110110010", "1000000001000", "1000001101100110", "10000011011111100",
  "0010010100111010", "1011110000110000", "10111000100100110", "101100010001100",
  "1011110101111010", "10111000110100000", "1000110111110110", "1011000001111100",
  "10111001101000010", "1011100010011000", "10000101001110", "1001000100000100",
  "1010110011010000", "1011000101010110", "10000101100011100", "1010110110010",
  "1011100000000000", "10100101011011110", "1000001100001100", "1011110000000010",
  "10111001111001000", "1001000000010110", "1011100000110100", "10111100011111010"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block055
