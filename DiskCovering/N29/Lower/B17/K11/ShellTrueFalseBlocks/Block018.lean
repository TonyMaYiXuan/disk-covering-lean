module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block018
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "110000110010", "01010011110", "010010010100", "010000001011",
  "0100000011111", "01000101", "010001001011", "0101000000000100",
  "1100011111010101", "110000110011110", "010110100000111", "0101001001100000",
  "1100101000111001", "0101000011100010", "01011010101100011", "010101111100",
  "1100000001111100", "010110010100101", "0101000001010000", "0101101010101001",
  "01010000101010010", "0100000011101011", "1000100001100100", "01010000101000101",
  "0001100001000110", "0101111000011111", "01010010010000000", "0101000000001000",
  "1100000001101001", "01010010010001010", "1100001101100010", "11000000010011",
  "11000000001000100", "01001010100101", "0101100101010110", "01011010001110111",
  "0101001001101000", "0101111110010001", "11000110010", "1100111100010010",
  "010000001001011", "01010000001000100"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block018
