module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block021
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1001010101010", "10011111010", "10001101010", "10011101001",
  "11100001", "100011111111", "10111111", "1000010110011111",
  "10100100101", "10010001011010011", "101110011111001", "1000010011001111",
  "10100101011010101", "100011011100011", "1000110100101001", "10101100100000111",
  "100001000111101", "100100000010011", "10000100101100001", "101111001101000",
  "1011110111000110", "10000101101001100", "1011000000100010", "1011000101011000",
  "10111101000001110", "100111110110100", "1001000101010010", "10001101101110000",
  "110000010001110", "10101001000100", "10111000001010010", "1000010001100101",
  "10000011001110011", "10101100111100001", "1011010001010111", "100011011110101",
  "10111100010101011", "001001000011001", "1000001100110111", "10110100010001101",
  "001001010000011", "1000010010111001", "100000110001111"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block021
