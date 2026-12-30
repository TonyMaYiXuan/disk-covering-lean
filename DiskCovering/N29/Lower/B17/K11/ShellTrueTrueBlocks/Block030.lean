module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block030
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "100101010111", "1001000000111", "1011000100001", "11101000010",
  "1010100101110", "1001010001", "0010010100011010", "1010100101111000",
  "10010001011010110", "101110011111100", "100011010011010", "10101100101011000",
  "100011011100110", "1000110100101100", "10101100110000010", "00110001000000",
  "100100000010110", "10000100101100100", "101111001101011", "1001000100001001",
  "10000101101001111", "1011000000100101", "1011000101011011", "1011111001001001",
  "100111110110111", "1001000101010101", "10001101101110011", "1110100101001001",
  "10101001000111", "10111000001010101", "1000010111010000", "10000011001110110",
  "10101100111100100", "101111000110010", "1001010101011000", "10111100010101110",
  "001001000011100", "10000101000010", "10111001011000000", "001001010000110",
  "1000010010111100", "1010111010"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block030
