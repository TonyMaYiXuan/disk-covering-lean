module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block024
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "10111110110", "100110010011", "100100011110", "00100010",
  "10000001001111", "101110001100", "100011110", "0010010100011000",
  "10100100110", "10010001011010100", "101110011111010", "100011010011000",
  "10100101011010110", "100011011100100", "1000110100101010", "10101100110000000",
  "100001000111110", "100100000010100", "10000100101100010", "101111001101001",
  "1011110111000111", "10000101101001101", "1011000000100011", "1011000101011001",
  "10111101000001111", "100111110110101", "1001000101010011", "10001101101110001",
  "110000010001111", "10101001000101", "10111000001010011", "1000010001100110",
  "10000011001110100", "10101100111100010", "101111000110000", "100011011110110",
  "10111100010101100", "001001000011010", "10000101000000", "10110100010001110",
  "001001010000100", "1000010010111010", "1010111000"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block024
