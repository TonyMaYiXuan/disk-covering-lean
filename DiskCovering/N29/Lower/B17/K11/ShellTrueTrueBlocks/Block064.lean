module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block064
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "0010010101101101", "1011000001001011", "10000100101101001", "101100010111111",
  "1000000100011101", "10000101101000011", "1000000101110001", "1001000101100111",
  "1000010110110101", "1000000001011", "1001110101001", "10000011011111111",
  "0010010100111101", "1011110000110011", "10111100010100001", "101100010001111",
  "1011110101111101", "10111000110100011", "1011111001100001", "1011000001111111",
  "10111001101000101", "1011100010011011", "100100001001001", "1001000100000111",
  "1010110011010011", "0010010100100001", "10000101100011111", "1010110110101",
  "1011100000000011", "10101100010001", "1000001100001111", "1011110000000101",
  "10111001111001011", "101001010101001", "1011100000110111", "10111100011111101"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block064
