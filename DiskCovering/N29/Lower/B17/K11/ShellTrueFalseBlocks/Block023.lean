module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block023
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "0101110100010111", "0001100011101000", "010000001100001", "010110110010",
  "0101000010000011", "0001100001100100", "0000100011001101", "110001000100110",
  "1100001001010111", "0101000010011000", "110000000000000", "1100000011001",
  "1100001000000001", "110000101110010", "01010000011110011", "0101000000011100",
  "0101100001010101", "01010000001011110", "0101001011000111", "0101001010000000",
  "11000011011101001", "1100000010110010", "110011101001010", "01010000101001011",
  "1100001000011011", "1100001111111100", "01011010001000101", "010110100111110",
  "0100100101011111", "01011010001001000", "1100001001111001", "0101001011111010",
  "010111100000011", "1100000010111011", "0001100010001100", "11000010011011101"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block023
