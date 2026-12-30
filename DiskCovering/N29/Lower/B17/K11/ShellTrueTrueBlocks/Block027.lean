module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block027
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "00100100000", "10110011011", "100101010110", "100100011011",
  "10110010110", "100101010010", "0010010100011001", "10100100111",
  "10010001011010101", "101110011111011", "100011010011001", "10100101011010111",
  "100011011100101", "1000110100101011", "10101100110000001", "100001000111111",
  "100100000010101", "10000100101100011", "101111001101010", "1001000100001000",
  "10000101101001110", "1011000000100100", "1011000101011010", "1011111001001000",
  "100111110110110", "1001000101010100", "10001101101110010", "1110100101001000",
  "10101001000110", "10111000001010100", "1000010001100111", "10000011001110101",
  "10101100111100011", "101111000110001", "100011011110111", "10111100010101101",
  "001001000011011", "10000101000001", "10110100010001111", "001001010000101",
  "1000010010111011", "1010111001"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block027
