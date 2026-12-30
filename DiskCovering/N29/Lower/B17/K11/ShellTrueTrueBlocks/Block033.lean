module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block033
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "100000100", "111010011101", "1011110101110", "0010010111",
  "110000010101", "0010010100010", "101100110010", "101000011",
  "0010010100011011", "1010100101111001", "10010001011010111", "101110011111101",
  "100011010011011", "10101100101011001", "100011011100111", "1000110100101101",
  "10101100110000011", "00110001000001", "100100000010111", "10000100101100101",
  "101111001101100", "1001000100001010", "10001101111111000", "1011000000100110",
  "1011000101011100", "1011111001001010", "1011110000001000", "1001000101010110",
  "10001101101110100", "1110100101001010", "110000010000000", "10111000001010110",
  "1000010111010001", "10000011001110111", "10101100111100101", "101111000110011",
  "1001010101011001", "10111100010101111", "001001000011101", "10000101000011",
  "10111001011000001", "001001010000111", "1000010010111101", "1010111011"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block033
