module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "010101001101", "11000011010", "10001000101", "0100000001",
  "01010011100", "01000001", "010001001001", "0101000000000010",
  "1100011111010011", "110000110011100", "010110100000101", "01001010101001110",
  "1000100001001111", "0101000011100000", "01011010101100001", "010101111010",
  "1100000001111010", "010110010100011", "0100000011110110", "100010000111111",
  "01010000101010000", "0100000011101001", "1000100001100010", "01010000101000011",
  "0001100001000100", "0101111000011101", "01011010101101110", "1100110000010110",
  "1100001101101111", "01010010010001000", "1100001101100000", "11000000010001",
  "11000000001000010", "01001010100011", "0101100101010100", "01011010001110101",
  "0100101010110110", "1100001001100111", "11000110000", "1100111100010000",
  "010000001001001", "01010000001000010"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012
