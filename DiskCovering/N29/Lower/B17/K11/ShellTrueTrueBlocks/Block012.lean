module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block012
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1110100101101", "1001000101110", "1011001100111", "100100011100",
  "100011000011", "111000001", "1000010110011100", "10100100010",
  "10010001011010000", "1000000000110", "1000010011001100", "10100101011010010",
  "100011011100000", "1011110001001110", "10101100100000100", "100001000111010",
  "100100000010000", "10000100100001110", "1011100000100101", "1011110111000011",
  "10000101101001001", "1001000100101111", "10101101110101", "10111101000001011",
  "100111110110001", "1011100011011111", "10000101100010101", "110000010001011",
  "10101001000001", "10110000011010111", "1000010001100010", "10000011001110000",
  "1000010011100110", "1011010001010100", "100011011110010", "10111100010101000",
  "1011110000111110", "1000001100110100", "10110100010001010", "001001010000000",
  "1110000001000110", "100000110001100"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block012
