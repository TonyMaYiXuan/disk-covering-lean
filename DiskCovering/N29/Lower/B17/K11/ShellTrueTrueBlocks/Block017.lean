module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block017
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010101000101", "1011010001100011", "10000101110010001", "10001101000111",
  "1000110110001101", "10000101110011011", "1000001101110001", "101100000001111",
  "1000010111011101", "101100000101011", "1011110101001001", "101110011000111",
  "1000110100100101000", "1010000100011000", "10111101000000001000", "1010010101111111000",
  "1000010101100101000", "10111001011001011000", "1000010011111001000", "111010010101111000",
  "10111100011110101000", "1000111111100011000", "10100101001001000", "10101100100001111000",
  "101111011101011", "101000010111001", "1001000100111111", "1011110000010101",
  "1000010110111011", "1011100101101001", "1000101100111111", "1000010110010101",
  "10000100100101011", "1010110011101001", "10110011010111", "10111101010001101"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block017
