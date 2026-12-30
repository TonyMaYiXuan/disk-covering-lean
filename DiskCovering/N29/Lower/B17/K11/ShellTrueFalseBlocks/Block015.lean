module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "010011101001", "0101110000011", "1100001110111", "010100101001",
  "010010100", "1100111111", "010001001010", "0101000000000011",
  "1100011111010100", "110000110011101", "010110100000110", "01001010101001111",
  "1100101000111000", "0101000011100001", "01011010101100010", "010101111011",
  "1100000001111011", "010110010100100", "0100000011110111", "0101101010101000",
  "01010000101010001", "0100000011101010", "1000100001100011", "01010000101000100",
  "0001100001000101", "0101111000011110", "01011010101101111", "1100110000010111",
  "1100000001101000", "01010010010001001", "1100001101100001", "11000000010010",
  "11000000001000011", "01001010100100", "0101100101010101", "01011010001110110",
  "0100101010110111", "0101111110010000", "11000110001", "1100111100010001",
  "010000001001010", "01010000001000011"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015
