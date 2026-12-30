module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block003
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000101100110", "10111000111111", "1011110111001", "1011011",
  "10110010111", "1001001", "1000010110011001", "1000110101101111",
  "10001101101111101", "1000000000011", "1000010011001001", "10001101111110111",
  "1000010010001101", "1011110001001011", "10101100100000001", "111000000101111",
  "1000010000101101", "10000100100001011", "1011100000100010", "1011110111000000",
  "10111101011000110", "1001000100101100", "10101101110010", "10111101000001000",
  "1000110111011110", "1011100011011100", "10000101100010010", "110000010001000",
  "1011100010101110", "10110000011010100", "100101010001111", "111000000000101",
  "1000010011100011", "1011010001010001", "100000110100111", "10110000011011101",
  "1011110000111011", "1000001100110001", "1010000101100111", "111010010000101",
  "1110000001000011", "100000110001001"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block003
