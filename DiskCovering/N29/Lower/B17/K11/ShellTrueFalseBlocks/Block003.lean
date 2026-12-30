module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "10001000001", "110000101000", "010111101100", "00001000111",
  "010111010000", "110110", "01011100001", "0001100001101110",
  "0001100011101111", "1100011111010000", "110000110011001", "010110100000010",
  "01001010101001011", "1000100001001100", "0001100011000101", "01011010001111110",
  "0101000010011111", "110000000000111", "010110010100000", "0100000011110011",
  "100010000111100", "01010000100101101", "0101001011100110", "0101111010011111",
  "01010000101000000", "0001100001000001", "0101111000011010", "01011010101101011",
  "1100110000010011", "1100001101101100", "01010000111100101", "0101001000101",
  "0100000011100110", "01011010001101111", "01001010100000", "0101100101010001",
  "01011010001110010", "0100101010110011", "1100001001100100", "110000100100101",
  "1100000001100101", "1100011111011110", "10001000010100111"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003
