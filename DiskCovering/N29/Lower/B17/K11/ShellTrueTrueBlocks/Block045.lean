module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block045
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "001001011010", "10111101111", "111000000001", "10110101",
  "100110010010", "100101010011", "110000011", "100100000110",
  "11101001111", "0010010100011111", "1010100101111101", "10101100101000011",
  "100100011001001", "100011010011111", "10101100101011101", "1001000100110011",
  "100100001000001", "10101100110000111", "00110001000101", "101110011001011",
  "10000101110000001", "1001010100000000", "1001000100001110", "10001101111111100",
  "1000001101101010", "1001000101001000", "1011111001001110", "1011110000001100",
  "1001000111011010", "10010001011011000", "1110100101001110", "110000010000100",
  "10111000011011010", "1000010111010101", "100001000001011", "1011111001000001",
  "101111000110111", "1001010101011101", "10000101111001011", "1000010011011001",
  "10000101000111", "10111001011000101", "1000110110101011", "1000010101001001",
  "1010111111"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block045
