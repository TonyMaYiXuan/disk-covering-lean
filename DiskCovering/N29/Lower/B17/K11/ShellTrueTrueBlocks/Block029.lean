module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block029
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010011110001", "1011010001100111", "10000101110010101", "10100101000011",
  "1011100111001001", "10000101110011111", "1000001101110101", "1011000101100011",
  "10000101111100001", "101100000101111", "1011110101001101", "1001000101000011",
  "1000110100100101100", "1010000100011100", "10111101000000001100", "1010010101111111100",
  "1000010101100101100", "10111001011001011100", "1000010011111001100", "111010010101111100",
  "10111100011110101100", "1000111111100011100", "10100101001001100", "10101100100001111100",
  "101111011101111", "101000010111101", "10101100101001011", "1110100000010001",
  "1000010110111111", "1011100101101101", "1001000110000011", "1000001100100001",
  "10000100100101111", "1010110011101101", "1010100101100011", "0010010100110001"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block029
