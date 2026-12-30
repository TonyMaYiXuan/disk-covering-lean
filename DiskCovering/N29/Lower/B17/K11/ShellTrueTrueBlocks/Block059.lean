module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block059
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1001000000000011", "1000110101101001", "10000101111010111", "001000110011101",
  "1000001101011011", "10001101111110001", "1000111111101111", "1011100000011101",
  "1001000000011011", "111000000101001", "100000010000111", "1011100000111101",
  "1001000101011100", "101111010101010", "10111101011000000", "1000000101111110",
  "1011000001110100", "10111100010111010", "1000110111011000", "1011100000001110",
  "10111101010000100", "1010010101000010", "1011100010101000", "10101100110011110",
  "100101010001001", "10101100000111", "101110011101101", "1000001010011",
  "100000110100001", "1001000100010111", "1011110000101101", "1000010001000011",
  "1010000101100001", "101101000111111", "1010110011011101", "1010010101110011"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block059
