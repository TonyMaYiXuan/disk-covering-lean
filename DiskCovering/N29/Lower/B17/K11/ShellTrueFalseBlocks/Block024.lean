module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block024
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1100010010", "110000111110", "110000101001", "0101000011011",
  "1001101", "100100", "00001001", "010001001101",
  "0101000000000110", "1100011111010111", "100010000000000", "1000100001000001",
  "0101001001100010", "1100101000111011", "0101000011100100", "01011010101100101",
  "010101111110", "1100000001111110", "010110010100111", "0101000001010010",
  "0101101010101011", "01010000101010100", "0100000011101101", "1000100001100110",
  "01010000101000111", "0101000011010000", "110000001010001", "01010010010000010",
  "0101000000001010", "1100000001101011", "01010010010001100", "1100001101100100",
  "11000000010101", "11000000001000110", "01001010100111", "1100001101111000",
  "01011010101000001", "0101001001101010", "0101111110010011", "11000110100",
  "1100111100010100", "010000001001101", "01010000001000110"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block024
