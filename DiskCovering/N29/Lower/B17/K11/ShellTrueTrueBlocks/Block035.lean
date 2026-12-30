module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block035
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010011110011", "101110001110001", "10000101110010111", "10100101000101",
  "1011100111001011", "10000101111011001", "1000001101110111", "1011000101100101",
  "10000101111100011", "001001011011001", "1011110101001111", "1001000101000101",
  "1000110100100101110", "1010000100011110", "10111101000000001110", "1010010101111111110",
  "1000010101100101110", "10111001011001011110", "1000010011111001110", "111010010101111110",
  "10111100011110101110", "1000111111100011110", "10100101001001110", "10101100100001111110",
  "1011110100100001", "101000010111111", "10101100101001101", "1110100000010011",
  "10000100011010001", "1011100101101111", "1001000110000101", "1000001100100011",
  "10010001001001001", "1010110011101111", "1010100101100101", "0010010100110011"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block035
