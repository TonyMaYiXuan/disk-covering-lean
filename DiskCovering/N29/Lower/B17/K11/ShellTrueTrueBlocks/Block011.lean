module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block011
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010101000011", "1011010001100001", "10000100101101111", "10001101000101",
  "1000110110001011", "10000101110011001", "1000000101110111", "101100000001101",
  "1000010111011011", "101100000101001", "1001110101111", "101110011000101",
  "1000110100100011", "1010000100001", "10111100010100111", "1010010101111101",
  "1000010101100011", "10111001011001001", "1011111001100111", "111010010101101",
  "10111100011110011", "1000111111100001", "100100001001111", "10101100100001101",
  "101111011101001", "0010010100100111", "1001000100111101", "1011110000010011",
  "1000010110111001", "10101100010111", "1000101100111101", "1000010110010011",
  "10000100100101001", "101001010101111", "10110011010101", "10111101010001011"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block011
