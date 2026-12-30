module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block015
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1011100010000", "101100100", "1000010011000", "1001111100",
  "10111001101001", "1000010110011101", "10100100011", "10010001011010001",
  "1000000000111", "1000010011001101", "10100101011010011", "100011011100001",
  "1011110001001111", "10101100100000101", "100001000111011", "100100000010001",
  "10000100100001111", "1011100000100110", "1011110111000100", "10000101101001010",
  "1011000000100000", "10101101110110", "10111101000001100", "100111110110010",
  "1001000101010000", "10000101100010110", "110000010001100", "10101001000010",
  "10111000001010000", "1000010001100011", "10000011001110001", "1000010011100111",
  "1011010001010101", "100011011110011", "10111100010101001", "1011110000111111",
  "1000001100110101", "10110100010001011", "001001010000001", "1110000001000111",
  "100000110001101"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block015
