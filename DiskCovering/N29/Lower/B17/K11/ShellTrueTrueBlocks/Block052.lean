module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block052
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "0010010101101001", "1000110110110111", "10000100100100101", "101100010111011",
  "1000000100011001", "10000100101000111", "1011111001101101", "1001000101100011",
  "1000010110110001", "101010010011111", "1000001101100101", "10000011011111011",
  "0010010100111001", "101011001001111", "10111000100100101", "101100010001011",
  "1011110101111001", "1011100001010111", "1000110111110101", "1011000001111011",
  "10111001101000001", "1011000101000111", "10000101001101", "1001000100000011",
  "1000010011101111", "1011000101010101", "10000101100011011", "1010110110001",
  "1000010101101111", "10100101011011101", "1000001100001011", "1011110000000001",
  "10101100110001111", "1001000000010101", "1011100000110011", "10111100011111001"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block052
