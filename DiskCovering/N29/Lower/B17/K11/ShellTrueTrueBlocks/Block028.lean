module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block028
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010111111001", "100001000000111", "10000011011110101", "1000110110100011",
  "111010010001001", "10000100011011111", "10111101011001101", "1000010110000011",
  "10000100101001001", "1010110010111111", "0010010100101101", "1010110011111011",
  "1011100001011001", "1011100001100111", "10111000001011101", "1010100100101011",
  "10111001010001", "10110100010000111", "1000110110010101", "1010101011",
  "10111000110101001", "1010110010001111", "1000010010011101", "10000101111101011",
  "1000000100100111", "1001000100011101", "10111100010110011", "1010110011100001",
  "1011100111000111", "10010001001000101", "001000110010011", "1010100100100001",
  "10101001011010111", "1000010110101101", "1001000111010011", "10111001111000001"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block028
