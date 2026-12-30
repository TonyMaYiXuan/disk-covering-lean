module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block038
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010011110100", "101110001110010", "10000101111010000", "10100101000110",
  "1011100111001100", "10000101111011010", "1000111111101000", "1011000101100110",
  "10000101111100100", "001001011011010", "100000010000000", "1001000101000110",
  "1000110100100101111", "1010000100011111", "10111101000000001111", "1010010101111111111",
  "1000010101100101111", "10111001011001011111", "1000010011111001111", "111010010101111111",
  "10111100011110101111", "1000111111100011111", "10100101001001111", "10101100100001111111",
  "1011110100100010", "10101100000000", "10101100101001110", "1110100000010100",
  "10000100011010010", "1001000100010000", "1001000110000110", "1000001100100100",
  "10010001001001010", "101101000111000", "1010100101100110", "0010010100110100"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block038
