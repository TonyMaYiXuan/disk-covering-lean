module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block040
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010111111101", "1000110110110011", "10000100100100001", "1000110110100111",
  "111010010001101", "10000100101000011", "1011111001101001", "1000010110000111",
  "10000100101001101", "101010010011011", "1000001101100001", "1010110011111111",
  "1011100001011101", "101011001001011", "10111000100100001", "1010100100101111",
  "10111001010101", "1011100001010011", "1000110111110001", "1010101111",
  "10111000110101101", "1011000101000011", "10000101001001", "10000101111101111",
  "1000010011101011", "1011000101010001", "10111100010110111", "1010110011100101",
  "1000010101101011", "10100101011011001", "001000110010111", "1010100100100101",
  "10101100110001011", "1001000000010001", "1001000111010111", "10111001111000101"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block040
