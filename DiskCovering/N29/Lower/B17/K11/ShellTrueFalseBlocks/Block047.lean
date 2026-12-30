module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block047
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "0001100001101100", "0001100011101101", "010000001100110", "010110110111",
  "010110100000000", "01001010101001001", "1000100001001010", "0001100011000011",
  "01011010001111100", "0101000010011101", "110000000000101", "1100000011110",
  "0100000011110001", "100010000111010", "01010000100101011", "0101001011100100",
  "0101111010011101", "01010000011111110", "1100000000010111", "0101111000011000",
  "01011010101101001", "1100110000010001", "1100001101101010", "01010000111100011",
  "0101001000011", "0100000011100100", "01011010001101101", "010111110110",
  "0101000001100111", "01011010001110000", "0100101010110001", "1100001001100010",
  "110000100100011", "1100000001100011", "1100011111011100", "10001000010100101"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block047
