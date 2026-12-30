module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block061
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "0010010101101100", "1011000001001010", "10000100101101000", "101100010111110",
  "1000000100011100", "10000101101000010", "1000000101110000", "1001000101100110",
  "1000010110110100", "1000000001010", "1001110101000", "10000011011111110",
  "0010010100111100", "1011110000110010", "10111100010100000", "101100010001110",
  "1011110101111100", "10111000110100010", "1011111001100000", "1011000001111110",
  "10111001101000100", "1011100010011010", "100100001001000", "1001000100000110",
  "1010110011010010", "0010010100100000", "10000101100011110", "1010110110100",
  "1011100000000010", "10101100010000", "1000001100001110", "1011110000000100",
  "10111001111001010", "101001010101000", "1011100000110110", "10111100011111100"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block061
