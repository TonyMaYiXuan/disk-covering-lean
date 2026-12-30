module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block039
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "10111000100101", "1000110101111", "1011100010110", "1001010101000",
  "1000110101100", "1000010010101", "1000001011", "101010011",
  "0010010100011101", "1010100101111011", "10101100101000001", "101110011111111",
  "100011010011101", "10101100101011011", "1001000100110001", "1000110100101111",
  "10101100110000101", "00110001000011", "101110011001001", "10000100101100111",
  "101111001101110", "1001000100001100", "10001101111111010", "1000001101101000",
  "1011000101011110", "1011111001001100", "1011110000001010", "1001000111011000",
  "10001101101110110", "1110100101001100", "110000010000010", "10111000011011000",
  "1000010111010011", "100001000001001", "10101100111100111", "101111000110101",
  "1001010101011011", "10000101111001001", "001001000011111", "10000101000101",
  "10111001011000011", "1000110110101001", "1000010010111111", "1010111101"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block039
