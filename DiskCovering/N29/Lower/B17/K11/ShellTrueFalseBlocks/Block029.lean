module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block029
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "0001100001101001", "0001100011101010", "010000001100011", "010110110100",
  "0101000010000101", "0001100001100110", "0000100011001111", "0001100011000000",
  "01011010001111001", "0101000010011010", "110000000000010", "1100000011011",
  "1100001000000011", "110000101110100", "01010000011110101", "0101000000011110",
  "0101100001010111", "01010000011111000", "1100000000010001", "0101001010000010",
  "11000011011101011", "1100000010110100", "110011101001100", "01010000101001101",
  "1100001000011101", "1100001111111110", "01011010001000111", "010111110000",
  "0101000001100001", "01011010001001010", "1100001001111011", "0101001011111100",
  "010111100000101", "1100000010111101", "0001100010001110", "11000010011011111"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block029
