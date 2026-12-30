module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "01000010111", "1100111000010", "010010101111", "100011",
  "00011000101", "010001001000", "0101000000000001", "1100011111010010",
  "110000110011011", "010110100000100", "01001010101001101", "1000100001001110",
  "0001100011000111", "01011010101100000", "010101111001", "1100000001111001",
  "010110010100010", "0100000011110101", "100010000111110", "01010000100101111",
  "0100000011101000", "1000100001100001", "01010000101000010", "0001100001000011",
  "0101111000011100", "01011010101101101", "1100110000010101", "1100001101101110",
  "01010000111100111", "0101001000111", "11000000010000", "11000000001000001",
  "01001010100010", "0101100101010011", "01011010001110100", "0100101010110101",
  "1100001001100110", "110000100100111", "1100000001100111", "010000001001000",
  "01010000001000001"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009
