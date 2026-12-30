module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block035
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "000110000110101001", "000110001110101101", "01000000110010001", "01011011010101",
  "010100001000011001", "000110000110011101", "100010000100100001", "000110001100000101",
  "0101101000111101001", "010100001001101101", "11000000000001101", "110000001110001",
  "1100001000000101", "110000101110110", "01010000011110111", "0101001011100000",
  "0101111010011001", "01010000011111010", "1100000000010011", "0101001010000100",
  "11000011011101101", "1100000010110110", "110011101001110", "01010000101001111",
  "1100001000011111", "0100000011100000", "01011010001101001", "010111110010",
  "0101000001100011", "01011010001001100", "1100001001111101", "0101001011111110",
  "010111100000111", "1100000010111111", "1100011111011000", "10001000010100001"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block035
