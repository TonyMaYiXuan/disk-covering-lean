module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block062
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1001000000000100", "1000110101101010", "10001101101111000", "001000110011110",
  "1000001101011100", "10001101111110010", "1000010010001000", "1011100000011110",
  "1001000000011100", "111000000101010", "1000010000101000", "1011100000111110",
  "1001000101011101", "101111010101011", "10111101011000001", "1000000101111111",
  "1011000001110101", "10111100010111011", "1000110111011001", "1011100000001111",
  "10111101010000101", "1010010101000011", "1011100010101001", "10101100110011111",
  "100101010001010", "111000000000000", "101110011101110", "1000001010100",
  "100000110100010", "10110000011011000", "1011110000101110", "1000010001000100",
  "1010000101100010", "111010010000000", "1010110011011110", "1010010101110100"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block062
