module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1100111000000", "01001101", "0100101010111", "100000",
  "01010100011", "0101111111", "0001100001101101", "0001100011101110",
  "010000001100111", "110000110011000", "010110100000001", "01001010101001010",
  "1000100001001011", "0001100011000100", "01011010001111101", "0101000010011110",
  "110000000000110", "1100000011111", "0100000011110010", "100010000111011",
  "01010000100101100", "0101001011100101", "0101111010011110", "01010000011111111",
  "0001100001000000", "0101111000011001", "01011010101101010", "1100110000010010",
  "1100001101101011", "01010000111100100", "0101001000100", "0100000011100101",
  "01011010001101110", "010111110111", "0101100101010000", "01011010001110001",
  "0100101010110010", "1100001001100011", "110000100100100", "1100000001100100",
  "1100011111011101", "10001000010100110"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000
