module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block071
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1001000000000111", "1000110101101101", "10001101101111011", "1000000000001",
  "1000001101011111", "10001101111110101", "1000010010001011", "1011110001001001",
  "1001000000011111", "111000000101101", "1000010000101011", "10000100100001001",
  "1011100000100000", "101111010101110", "10111101011000100", "1001000100101010",
  "10101101110000", "10111100010111110", "1000110111011100", "1011100011011010",
  "10000101100010000", "1010010101000110", "1011100010101100", "10110000011010010",
  "100101010001101", "111000000000011", "1000010011100001", "1000001010111",
  "100000110100101", "10110000011011011", "1011110000111001", "1000010001000111",
  "1010000101100101", "111010010000011", "1110000001000001", "1010010101110111"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block071
