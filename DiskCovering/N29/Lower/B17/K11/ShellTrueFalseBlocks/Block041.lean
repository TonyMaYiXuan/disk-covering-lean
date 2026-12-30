module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block041
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "000110000110101011", "000110001110101111", "01000000110010011", "01011011010111",
  "010100001000011011", "000110000110011111", "100010000100100011", "000110001100000111",
  "0101101000111101011", "010100001001101111", "11000000000001111", "110000001110011",
  "1100001000000111", "100010000111000", "01010000100101001", "0101001011100010",
  "0101111010011011", "01010000011111100", "1100000000010101", "0101001010000110",
  "11000011011101111", "1100001100010", "1100001101101000", "01010000111100001",
  "0101001000001", "0100000011100010", "01011010001101011", "010111110100",
  "0101000001100101", "01011010001001110", "1100001001111111", "1100001001100000",
  "110000100100001", "1100000001100001", "1100011111011010", "10001000010100011"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block041
