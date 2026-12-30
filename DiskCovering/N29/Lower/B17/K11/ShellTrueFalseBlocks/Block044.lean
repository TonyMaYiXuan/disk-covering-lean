module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block044
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "0001100001101011", "0001100011101100", "010000001100101", "010110110110",
  "0101000010000111", "01001010101001000", "1000100001001001", "0001100011000010",
  "01011010001111011", "0101000010011100", "110000000000100", "1100000011101",
  "0100000011110000", "100010000111001", "01010000100101010", "0101001011100011",
  "0101111010011100", "01010000011111101", "1100000000010110", "0101001010000111",
  "01011010101101000", "1100110000010000", "1100001101101001", "01010000111100010",
  "0101001000010", "0100000011100011", "01011010001101100", "010111110101",
  "0101000001100110", "01011010001001111", "0100101010110000", "1100001001100001",
  "110000100100010", "1100000001100010", "1100011111011011", "10001000010100100"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block044
