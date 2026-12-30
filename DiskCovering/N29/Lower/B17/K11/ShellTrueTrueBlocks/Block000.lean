module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block000
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "100011001", "1011010000", "10101100011", "1011110001000",
  "100101001", "1000010110011000", "1000110101101110", "10001101101111100",
  "1000000000010", "1000010011001000", "10001101111110110", "1000010010001100",
  "1011110001001010", "10101100100000000", "111000000101110", "1000010000101100",
  "10000100100001010", "1011100000100001", "101111010101111", "10111101011000101",
  "1001000100101011", "10101101110001", "10111100010111111", "1000110111011101",
  "1011100011011011", "10000101100010001", "1010010101000111", "1011100010101101",
  "10110000011010011", "100101010001110", "111000000000100", "1000010011100010",
  "1011010001010000", "100000110100110", "10110000011011100", "1011110000111010",
  "1000001100110000", "1010000101100110", "111010010000100", "1110000001000010",
  "100000110001000"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block000
