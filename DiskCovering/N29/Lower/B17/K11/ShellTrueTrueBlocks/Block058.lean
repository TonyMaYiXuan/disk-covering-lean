module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block058
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "0010010101101011", "1011000001001001", "10000100100100111", "101100010111101",
  "1000000100011011", "10000101101000001", "1011111001101111", "1001000101100101",
  "1000010110110011", "1000000001001", "1000001101100111", "10000011011111101",
  "0010010100111011", "1011110000110001", "10111000100100111", "101100010001101",
  "1011110101111011", "10111000110100001", "1000110111110111", "1011000001111101",
  "10111001101000011", "1011100010011001", "10000101001111", "1001000100000101",
  "1010110011010001", "1011000101010111", "10000101100011101", "1010110110011",
  "1011100000000001", "10100101011011111", "1000001100001101", "1011110000000011",
  "10111001111001001", "1001000000010111", "1011100000110101", "10111100011111011"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block058
