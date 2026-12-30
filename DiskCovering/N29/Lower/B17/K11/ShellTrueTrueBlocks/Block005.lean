module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block005
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010101000001", "1011000001001111", "10000100101101101", "10001101000011",
  "1000110110001001", "10000101101000111", "1000000101110101", "101100000001011",
  "1000010111011001", "1000000001111", "1001110101101", "101110011000011",
  "1000110100100001", "1011110000110111", "10111100010100101", "1010010101111011",
  "1000010101100001", "10111000110100111", "1011111001100101", "111010010101011",
  "10111100011110001", "1011100010011111", "100100001001101", "10101100100001011",
  "1010110011010111", "0010010100100101", "1001000100111011", "1011110000010001",
  "1011100000000111", "10101100010101", "1000101100111011", "1000010110010001",
  "10111001111001111", "101001010101101", "10110011010011", "10111101010001001"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block005
