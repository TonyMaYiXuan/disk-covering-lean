module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block020
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "010111010001011011", "01010011011111111", "01000000110000011", "01011011000111",
  "010100001000001011", "000110000110001111", "000010001100110011", "11000100010010111",
  "110000100101011011", "000110001110011111", "100010000101111111", "110000001100011",
  "1100001000000000", "110000101110001", "01010000011110010", "0101000000011011",
  "0101100001010100", "01010000001011101", "0101001011000110", "010000001101111",
  "11000011011101000", "1100000010110001", "110011101001001", "01010000101001010",
  "1100001000011010", "1100001111111011", "01011010001000100", "010110100111101",
  "0100100101011110", "01010011111100111", "1100001001111000", "0101001011111001",
  "010111100000010", "1100000010111010", "0001100010001011", "11000010011011100"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block020
