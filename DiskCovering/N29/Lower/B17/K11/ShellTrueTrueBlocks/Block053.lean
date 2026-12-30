module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block053
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1001000000000001", "101110001110111", "10000101111010101", "001000110011011",
  "1000001101011001", "10000101111011111", "1000111111101101", "1011100000011011",
  "1001000000011001", "001001011011111", "100000010000101", "1011100000111011",
  "1001000101011010", "101111010101000", "10111101000000110", "1000000101111100",
  "1011000001110010", "10111100010111000", "1000010011111110", "1011100000001100",
  "10111101010000010", "1010010101000000", "10100101001110", "10101100110011100",
  "1011110100100111", "10101100000101", "101110011101011", "1000001010001",
  "10000100011010111", "1001000100010101", "1011110000101011", "1000010001000001",
  "10010001001001111", "101101000111101", "1010110011011011", "1010010101110001"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block053
