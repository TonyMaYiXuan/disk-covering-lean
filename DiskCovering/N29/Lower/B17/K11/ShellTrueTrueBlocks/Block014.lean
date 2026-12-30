module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block014
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010101000100", "1011010001100010", "10000101110010000", "10001101000110",
  "1000110110001100", "10000101110011010", "1000001101110000", "101100000001110",
  "1000010111011100", "101100000101010", "1011110101001000", "101110011000110",
  "1000110100100100", "1010000100010", "10111101000000000", "1010010101111110",
  "1000010101100100", "10111001011001010", "1000010011111000", "111010010101110",
  "10111100011110100", "1000111111100010", "10100101001000", "10101100100001110",
  "101111011101010", "101000010111000", "1001000100111110", "1011110000010100",
  "1000010110111010", "1011100101101000", "1000101100111110", "1000010110010100",
  "10000100100101010", "1010110011101000", "10110011010110", "10111101010001100"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block014
