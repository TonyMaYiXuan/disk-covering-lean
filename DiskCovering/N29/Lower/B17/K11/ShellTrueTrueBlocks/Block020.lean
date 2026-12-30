module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block020
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010101000110", "1011010001100100", "10000101110010010", "10100101000000",
  "1000110110001110", "10000101110011100", "1000001101110010", "1011000101100000",
  "1000010111011110", "101100000101100", "1011110101001010", "1001000101000000",
  "1000110100100101001", "1010000100011001", "10111101000000001001", "1010010101111111001",
  "1000010101100101001", "10111001011001011001", "1000010011111001001", "111010010101111001",
  "10111100011110101001", "1000111111100011001", "10100101001001001", "10101100100001111001",
  "101111011101100", "101000010111010", "10101100101001000", "1011110000010110",
  "1000010110111100", "1011100101101010", "1001000110000000", "1000010110010110",
  "10000100100101100", "1010110011101010", "1010100101100000", "10111101010001110"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block020
