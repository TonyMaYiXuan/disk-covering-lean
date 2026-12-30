module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block023
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010101000111", "1011010001100101", "10000101110010011", "10100101000001",
  "1000110110001111", "10000101110011101", "1000001101110011", "1011000101100001",
  "1000010111011111", "101100000101101", "1011110101001011", "1001000101000001",
  "1000110100100101010", "1010000100011010", "10111101000000001010", "1010010101111111010",
  "1000010101100101010", "10111001011001011010", "1000010011111001010", "111010010101111010",
  "10111100011110101010", "1000111111100011010", "10100101001001010", "10101100100001111010",
  "101111011101101", "101000010111011", "10101100101001001", "1011110000010111",
  "1000010110111101", "1011100101101011", "1001000110000001", "1000010110010111",
  "10000100100101101", "1010110011101011", "1010100101100001", "10111101010001111"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block023
