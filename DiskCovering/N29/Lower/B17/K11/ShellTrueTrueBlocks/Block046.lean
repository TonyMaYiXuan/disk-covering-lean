module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block046
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010111111111", "1000110110110101", "10000100100100011", "101100010111001",
  "111010010001111", "10000100101000101", "1011111001101011", "1001000101100001",
  "10000100101001111", "101010010011101", "1000001101100011", "10000011011111001",
  "1011100001011111", "101011001001101", "10111000100100011", "101100010001001",
  "10111001010111", "1011100001010101", "1000110111110011", "1011000001111001",
  "10111000110101111", "1011000101000101", "10000101001011", "1001000100000001",
  "1000010011101101", "1011000101010011", "10000101100011001", "1010110011100111",
  "1000010101101101", "10100101011011011", "1000001100001001", "1010100100100111",
  "10101100110001101", "1001000000010011", "1011100000110001", "10111001111000111"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block046
