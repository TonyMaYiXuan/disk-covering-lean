module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block032
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "000110000110101000", "000110001110101100", "01000000110010000", "01011011010100",
  "010100001000011000", "000110000110011100", "100010000100100000", "000110001100000100",
  "0101101000111101000", "010100001001101100", "11000000000001100", "110000001110000",
  "1100001000000100", "110000101110101", "01010000011110110", "0101000000011111",
  "0101111010011000", "01010000011111001", "1100000000010010", "0101001010000011",
  "11000011011101100", "1100000010110101", "110011101001101", "01010000101001110",
  "1100001000011110", "1100001111111111", "01011010001101000", "010111110001",
  "0101000001100010", "01011010001001011", "1100001001111100", "0101001011111101",
  "010111100000110", "1100000010111110", "0001100010001111", "10001000010100000"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block032
