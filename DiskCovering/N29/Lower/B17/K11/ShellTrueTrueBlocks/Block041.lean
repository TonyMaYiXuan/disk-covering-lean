module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block041
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010011110101", "101110001110011", "10000101111010001", "10100101000111",
  "1011100111001101", "10000101111011011", "1000111111101001", "1011000101100111",
  "10000101111100101", "001001011011011", "100000010000001", "1001000101000111",
  "1000110100100110", "1010000100100", "10111101000000010", "1000000101111000",
  "1000010101100110", "10111001011001100", "1000010011111010", "1011100000001000",
  "10111100011110110", "1000111111100100", "10100101001010", "10101100110011000",
  "1011110100100011", "10101100000001", "10101100101001111", "1110100000010101",
  "10000100011010011", "1001000100010001", "1001000110000111", "1000001100100101",
  "10010001001001011", "101101000111001", "1010100101100111", "0010010100110101"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block041
