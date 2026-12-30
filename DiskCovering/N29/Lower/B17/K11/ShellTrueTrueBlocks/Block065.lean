module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block065
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1001000000000101", "1000110101101011", "10001101101111001", "001000110011111",
  "1000001101011101", "10001101111110011", "1000010010001001", "1011100000011111",
  "1001000000011101", "111000000101011", "1000010000101001", "1011100000111111",
  "1001000101011110", "101111010101100", "10111101011000010", "1001000100101000",
  "1011000001110110", "10111100010111100", "1000110111011010", "1011100011011000",
  "10111101010000110", "1010010101000100", "1011100010101010", "10110000011010000",
  "100101010001011", "111000000000001", "101110011101111", "1000001010101",
  "100000110100011", "10110000011011001", "1011110000101111", "1000010001000101",
  "1010000101100011", "111010010000001", "1010110011011111", "1010010101110101"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block065
