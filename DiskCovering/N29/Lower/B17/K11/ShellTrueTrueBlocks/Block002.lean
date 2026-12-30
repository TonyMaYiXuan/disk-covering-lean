module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block002
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010101000000", "1011000001001110", "10000100101101100", "10001101000010",
  "1000110110001000", "10000101101000110", "1000000101110100", "101100000001010",
  "1000010111011000", "1000000001110", "1001110101100", "101110011000010",
  "1000110100100000", "1011110000110110", "10111100010100100", "1010010101111010",
  "1000010101100000", "10111000110100110", "1011111001100100", "111010010101010",
  "10111100011110000", "1011100010011110", "100100001001100", "10101100100001010",
  "1010110011010110", "0010010100100100", "1001000100111010", "1011110000010000",
  "1011100000000110", "10101100010100", "1000101100111010", "1000010110010000",
  "10111001111001110", "101001010101100", "10110011010010", "10111101010001000"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block002
