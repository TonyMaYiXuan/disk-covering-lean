module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block030
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1001100", "010011100", "0101111000010", "0101010010",
  "010100110110", "010111100100", "010110011", "010001001111",
  "0001100001001000", "11001011001", "100010000000010", "1000100001000011",
  "0101001001100100", "1100101000111101", "0101000011100110", "01011010101100111",
  "0101111001011000", "010100000100000", "01010000000101001", "010100000101001101",
  "010110101010110001", "0101000010101010101", "010000001110111001", "100010000110011101",
  "0101000010101100001", "010100001101000101", "11000000101001001", "0101001001000001101",
  "010100000000101101", "110000000110110001", "0101001001000110101", "1100001101100110",
  "11000000010111", "11000000011101000", "0101100000001", "1100001101111010",
  "01011010101000011", "0101001001101100", "0101111110010101", "11000110110",
  "1100111100010110", "010000001001111", "01010010111010000"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block030
