module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block068
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1001000000000110", "1000110101101100", "10001101101111010", "1000000000000",
  "1000001101011110", "10001101111110100", "1000010010001010", "1011110001001000",
  "1001000000011110", "111000000101100", "1000010000101010", "10000100100001000",
  "1001000101011111", "101111010101101", "10111101011000011", "1001000100101001",
  "1011000001110111", "10111100010111101", "1000110111011011", "1011100011011001",
  "10111101010000111", "1010010101000101", "1011100010101011", "10110000011010001",
  "100101010001100", "111000000000010", "1000010011100000", "1000001010110",
  "100000110100100", "10110000011011010", "1011110000111000", "1000010001000110",
  "1010000101100100", "111010010000010", "1110000001000000", "1010010101110110"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block068
