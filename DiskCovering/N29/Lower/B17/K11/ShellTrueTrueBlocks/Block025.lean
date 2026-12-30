module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block025
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010111111000", "100001000000110", "10000011011110100", "1000110110100010",
  "111010010001000", "10000100011011110", "10111101011001100", "1000010110000010",
  "10000100101001000", "1010110010111110", "0010010100101100", "1010110011111010",
  "1011100001011000", "1011100001100110", "10111000001011100", "1010100100101010",
  "10111001010000", "10110100010000110", "1000110110010100", "1010101010",
  "10111000110101000", "1010110010001110", "1000010010011100", "10000101111101010",
  "1000000100100110", "1001000100011100", "10111100010110010", "1010110011100000",
  "1011100111000110", "10010001001000100", "001000110010010", "1010100100100000",
  "10101001011010110", "1000010110101100", "1001000111010010", "10111001111000000"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block025
