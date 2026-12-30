module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block038
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "000110000110101010", "000110001110101110", "01000000110010010", "01011011010110",
  "010100001000011010", "000110000110011110", "100010000100100010", "000110001100000110",
  "0101101000111101010", "010100001001101110", "11000000000001110", "110000001110010",
  "1100001000000110", "110000101110111", "01010000100101000", "0101001011100001",
  "0101111010011010", "01010000011111011", "1100000000010100", "0101001010000101",
  "11000011011101110", "1100000010110111", "110011101001111", "01010000111100000",
  "0101001000000", "0100000011100001", "01011010001101010", "010111110011",
  "0101000001100100", "01011010001001101", "1100001001111110", "0101001011111111",
  "110000100100000", "1100000001100000", "1100011111011001", "10001000010100010"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block038
