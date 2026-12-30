module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "01011000011", "01010011010", "11001100001", "01010101",
  "11000101", "01001001011", "11001010000", "0100000010101001",
  "01011010100010", "1101011011", "110001000101100", "0101110100011101",
  "1100101000110110", "000110000101111", "0101101000101000", "11000000001010001",
  "0100100101010010", "0101000010111010", "01010000011101011", "0101111001010000",
  "110001110101001", "01010000111101010", "0101000010001011", "1100000000110100",
  "01010000101011101", "0101000011010110", "110000001010111", "01011010101001000",
  "0101001001001000", "010110000100001", "01010011111101010", "1000100001101000",
  "0101001011110001", "01011010001100010", "110011100101011", "1100111110010100",
  "11000000001001101", "1100001000001110", "000110001001111", "0101001111101000",
  "0001100011011000", "01010000111111001", "1100101000101010"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013
