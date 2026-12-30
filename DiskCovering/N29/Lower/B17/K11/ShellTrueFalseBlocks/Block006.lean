module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "01010011101", "1100001110110", "010101001100", "0101001111100",
  "1000101011001", "01001011", "0001100001101111", "0101000000000000",
  "1100011111010001", "110000110011010", "010110100000011", "01001010101001100",
  "1000100001001101", "0001100011000110", "01011010001111111", "010101111000",
  "1100000001111000", "010110010100001", "0100000011110100", "100010000111101",
  "01010000100101110", "0101001011100111", "1000100001100000", "01010000101000001",
  "0001100001000010", "0101111000011011", "01011010101101100", "1100110000010100",
  "1100001101101101", "01010000111100110", "0101001000110", "0100000011100111",
  "11000000001000000", "01001010100001", "0101100101010010", "01011010001110011",
  "0100101010110100", "1100001001100101", "110000100100110", "1100000001100110",
  "1100011111011111", "01010000001000000"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006
