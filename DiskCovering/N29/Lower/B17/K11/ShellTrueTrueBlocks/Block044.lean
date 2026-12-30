module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block044
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010011110110", "101110001110100", "10000101111010010", "001000110011000",
  "1011100111001110", "10000101111011100", "1000111111101010", "1011100000011000",
  "10000101111100110", "001001011011100", "100000010000010", "1011100000111000",
  "1000110100100111", "1010000100101", "10111101000000011", "1000000101111001",
  "1000010101100111", "10111001011001101", "1000010011111011", "1011100000001001",
  "10111100011110111", "1000111111100101", "10100101001011", "10101100110011001",
  "1011110100100100", "10101100000010", "101110011101000", "1110100000010110",
  "10000100011010100", "1001000100010010", "1011110000101000", "1000001100100110",
  "10010001001001100", "101101000111010", "1010110011011000", "0010010100110110"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block044
