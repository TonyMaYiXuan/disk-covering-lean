module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block008
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010101000010", "1011010001100000", "10000100101101110", "10001101000100",
  "1000110110001010", "10000101110011000", "1000000101110110", "101100000001100",
  "1000010111011010", "101100000101000", "1001110101110", "101110011000100",
  "1000110100100010", "1010000100000", "10111100010100110", "1010010101111100",
  "1000010101100010", "10111001011001000", "1011111001100110", "111010010101100",
  "10111100011110010", "1000111111100000", "100100001001110", "10101100100001100",
  "101111011101000", "0010010100100110", "1001000100111100", "1011110000010010",
  "1000010110111000", "10101100010110", "1000101100111100", "1000010110010010",
  "10000100100101000", "101001010101110", "10110011010100", "10111101010001010"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block008
