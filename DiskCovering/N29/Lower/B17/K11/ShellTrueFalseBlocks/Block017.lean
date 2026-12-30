module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block017
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "010111010001011010", "01010011011111110", "01000000110000010", "01011011000110",
  "010100001000001010", "000110000110001110", "000010001100110010", "11000100010010110",
  "110000100101011010", "000110001110011110", "100010000101111110", "110000001100010",
  "0101101010111111", "110000101110000", "01010000011110001", "0101000000011010",
  "0101100001010011", "01010000001011100", "0101001011000101", "010000001101110",
  "11000010011010111", "1100000010110000", "110011101001000", "01010000101001001",
  "1100001000011001", "1100001111111010", "01011010001000011", "010110100111100",
  "0100100101011101", "01010011111100110", "100010001111111", "0101001011111000",
  "010111100000001", "1100000010111001", "0001100010001010", "11000010011011011"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block017
