module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block032
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010011110010", "101110001110000", "10000101110010110", "10100101000100",
  "1011100111001010", "10000101111011000", "1000001101110110", "1011000101100100",
  "10000101111100010", "001001011011000", "1011110101001110", "1001000101000100",
  "1000110100100101101", "1010000100011101", "10111101000000001101", "1010010101111111101",
  "1000010101100101101", "10111001011001011101", "1000010011111001101", "111010010101111101",
  "10111100011110101101", "1000111111100011101", "10100101001001101", "10101100100001111101",
  "1011110100100000", "101000010111110", "10101100101001100", "1110100000010010",
  "10000100011010000", "1011100101101110", "1001000110000100", "1000001100100010",
  "10010001001001000", "1010110011101110", "1010100101100100", "0010010100110010"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block032
