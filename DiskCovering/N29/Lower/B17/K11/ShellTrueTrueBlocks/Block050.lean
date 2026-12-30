module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block050
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1001000000000000", "101110001110110", "10000101111010100", "001000110011010",
  "1000001101011000", "10000101111011110", "1000111111101100", "1011100000011010",
  "1001000000011000", "001001011011110", "100000010000100", "1011100000111010",
  "1001000101011001", "1010000100111", "10111101000000101", "1000000101111011",
  "1011000001110001", "10111001011001111", "1000010011111101", "1011100000001011",
  "10111101010000001", "1000111111100111", "10100101001101", "10101100110011011",
  "1011110100100110", "10101100000100", "101110011101010", "1000001010000",
  "10000100011010110", "1001000100010100", "1011110000101010", "1000010001000000",
  "10010001001001110", "101101000111100", "1010110011011010", "1010010101110000"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block050
