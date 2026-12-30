module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block034
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010111111011", "1000110110110001", "10000011011110111", "1000110110100101",
  "111010010001011", "10000100101000001", "10111101011001111", "1000010110000101",
  "10000100101001011", "101010010011001", "0010010100101111", "1010110011111101",
  "1011100001011011", "101011001001001", "10111000001011111", "1010100100101101",
  "10111001010011", "1011100001010001", "1000110110010111", "1010101101",
  "10111000110101011", "1011000101000001", "1000010010011111", "10000101111101101",
  "1000010011101001", "1001000100011111", "10111100010110101", "1010110011100011",
  "1000010101101001", "10010001001000111", "001000110010101", "1010100100100011",
  "10101100110001001", "1000010110101111", "1001000111010101", "10111001111000011"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block034
