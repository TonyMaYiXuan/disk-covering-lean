module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block026
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "0001100001101000", "0001100011101001", "010000001100010", "010110110011",
  "0101000010000100", "0001100001100101", "0000100011001110", "110001000100111",
  "01011010001111000", "0101000010011001", "110000000000001", "1100000011010",
  "1100001000000010", "110000101110011", "01010000011110100", "0101000000011101",
  "0101100001010110", "01010000001011111", "1100000000010000", "0101001010000001",
  "11000011011101010", "1100000010110011", "110011101001011", "01010000101001100",
  "1100001000011100", "1100001111111101", "01011010001000110", "010110100111111",
  "0101000001100000", "01011010001001001", "1100001001111010", "0101001011111011",
  "010111100000100", "1100000010111100", "0001100010001101", "11000010011011110"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block026
