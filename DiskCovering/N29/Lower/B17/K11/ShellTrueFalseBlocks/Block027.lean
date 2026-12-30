module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block027
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "01010010101", "11010011001", "110001001101", "1000100010010",
  "110000111010", "100010100", "1100111101", "010001001110",
  "0101000000000111", "11001011000", "100010000000001", "1000100001000010",
  "0101001001100011", "1100101000111100", "0101000011100101", "01011010101100110",
  "010101111111", "1100000001111111", "01010000000101000", "010100000101001100",
  "010110101010110000", "0101000010101010100", "010000001110111000", "100010000110011100",
  "0101000010101100000", "010100001101000100", "11000000101001000", "0101001001000001100",
  "010100000000101100", "110000000110110000", "0101001001000110100", "1100001101100101",
  "11000000010110", "11000000001000111", "0101100000000", "1100001101111001",
  "01011010101000010", "0101001001101011", "0101111110010100", "11000110101",
  "1100111100010101", "010000001001110", "01010000001000111"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block027
