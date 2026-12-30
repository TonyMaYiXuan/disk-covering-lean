module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block021
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "0100111011010", "0100100100", "1100110000011", "011",
  "01000010110", "00011001", "010001001100", "0101000000000101",
  "1100011111010110", "110000110011111", "1000100001000000", "0101001001100001",
  "1100101000111010", "0101000011100011", "01011010101100100", "010101111101",
  "1100000001111101", "010110010100110", "0101000001010001", "0101101010101010",
  "01010000101010011", "0100000011101100", "1000100001100101", "01010000101000110",
  "0001100001000111", "110000001010000", "01010010010000001", "0101000000001001",
  "1100000001101010", "01010010010001011", "1100001101100011", "11000000010100",
  "11000000001000101", "01001010100110", "0101100101010111", "01011010101000000",
  "0101001001101001", "0101111110010010", "11000110011", "1100111100010011",
  "010000001001100", "01010000001000101"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block021
