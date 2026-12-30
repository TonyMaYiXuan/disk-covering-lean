module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block031
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010111111010", "1000110110110000", "10000011011110110", "1000110110100100",
  "111010010001010", "10000100101000000", "10111101011001110", "1000010110000100",
  "10000100101001010", "101010010011000", "0010010100101110", "1010110011111100",
  "1011100001011010", "101011001001000", "10111000001011110", "1010100100101100",
  "10111001010010", "1011100001010000", "1000110110010110", "1010101100",
  "10111000110101010", "1011000101000000", "1000010010011110", "10000101111101100",
  "1000010011101000", "1001000100011110", "10111100010110100", "1010110011100010",
  "1000010101101000", "10010001001000110", "001000110010100", "1010100100100010",
  "10101100110001000", "1000010110101110", "1001000111010100", "10111001111000010"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block031
