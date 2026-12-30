module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block042
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "01001010101000", "0000100011000", "0100000000", "0101100100",
  "111", "0101010000", "01010110", "000110001111",
  "0100011", "100010000001011", "0001100001001100", "11001011101",
  "100010000000110", "1000100001000111", "1100101000110000", "000110000101001",
  "0101001010001010", "10001000010101011", "0101111001011100", "010100000100100",
  "01010000000101101", "0101000001010101", "0101101010101110", "01010000101010111",
  "0101000010001000", "1100000000110001", "01010000101011010", "0101000011010011",
  "110000001010100", "01010010010000101", "0101000000001101", "1100000001101110",
  "01010010010001111", "0001100011010010", "0100000010001011", "11000000011101100",
  "0101100000101", "1100001101111110", "01011010101000111", "1100001000001000",
  "000110001001001", "0100000010000010", "0001100011001010", "010100001100011",
  "01010010111010100"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block042
