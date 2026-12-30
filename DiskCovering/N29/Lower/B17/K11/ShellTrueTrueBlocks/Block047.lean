module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block047
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010011110111", "101110001110101", "10000101111010011", "001000110011001",
  "1011100111001111", "10000101111011101", "1000111111101011", "1011100000011001",
  "10000101111100111", "001001011011101", "100000010000011", "1011100000111001",
  "1001000101011000", "1010000100110", "10111101000000100", "1000000101111010",
  "1011000001110000", "10111001011001110", "1000010011111100", "1011100000001010",
  "10111101010000000", "1000111111100110", "10100101001100", "10101100110011010",
  "1011110100100101", "10101100000011", "101110011101001", "1110100000010111",
  "10000100011010101", "1001000100010011", "1011110000101001", "1000001100100111",
  "10010001001001101", "101101000111011", "1010110011011001", "0010010100110111"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block047
