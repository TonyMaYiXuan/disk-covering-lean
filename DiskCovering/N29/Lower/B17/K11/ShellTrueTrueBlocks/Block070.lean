module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block070
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "0010010101101111", "1011000001001101", "10000100101101011", "10001101000001",
  "1000000100011111", "10000101101000101", "1000000101110011", "101100000001001",
  "1000010110110111", "1000000001101", "1001110101011", "101110011000001",
  "0010010100111111", "1011110000110101", "10111100010100011", "1010010101111001",
  "1011110101111111", "10111000110100101", "1011111001100011", "111010010101001",
  "10111001101000111", "1011100010011101", "100100001001011", "10101100100001001",
  "1010110011010101", "0010010100100011", "1001000100111001", "1010110110111",
  "1011100000000101", "10101100010011", "1000101100111001", "1011110000000111",
  "10111001111001101", "101001010101011", "10110011010001", "10111100011111111"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block070
