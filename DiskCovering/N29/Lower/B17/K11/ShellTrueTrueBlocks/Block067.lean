module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block067
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "0010010101101110", "1011000001001100", "10000100101101010", "10001101000000",
  "1000000100011110", "10000101101000100", "1000000101110010", "101100000001000",
  "1000010110110110", "1000000001100", "1001110101010", "101110011000000",
  "0010010100111110", "1011110000110100", "10111100010100010", "1010010101111000",
  "1011110101111110", "10111000110100100", "1011111001100010", "111010010101000",
  "10111001101000110", "1011100010011100", "100100001001010", "10101100100001000",
  "1010110011010100", "0010010100100010", "1001000100111000", "1010110110110",
  "1011100000000100", "10101100010010", "1000101100111000", "1011110000000110",
  "10111001111001100", "101001010101010", "10110011010000", "10111100011111110"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block067
