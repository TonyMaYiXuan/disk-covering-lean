module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block009
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "100011111010", "1011001100110", "101110000100", "11000000000",
  "100100011010", "1000010110011011", "10100100001", "10001101101111111",
  "1000000000101", "1000010011001011", "10100101011010001", "1000010010001111",
  "1011110001001101", "10101100100000011", "100001000111001", "1000010000101111",
  "10000100100001101", "1011100000100100", "1011110111000010", "10000101101001000",
  "1001000100101110", "10101101110100", "10111101000001010", "100111110110000",
  "1011100011011110", "10000101100010100", "110000010001010", "10101001000000",
  "10110000011010110", "1000010001100001", "111000000000111", "1000010011100101",
  "1011010001010011", "100011011110001", "10110000011011111", "1011110000111101",
  "1000001100110011", "10110100010001001", "111010010000111", "1110000001000101",
  "100000110001011"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block009
