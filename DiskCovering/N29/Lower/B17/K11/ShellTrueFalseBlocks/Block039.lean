module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block039
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1100001000010", "010010101110", "010011101000", "110000110000",
  "010101110", "1000100011011", "01001100", "0101110000010",
  "01011101001", "100010000001010", "0001100001001011", "11001011100",
  "100010000000101", "1000100001000110", "0101001001100111", "000110000101000",
  "0101001010001001", "10001000010101010", "0101111001011011", "010100000100011",
  "01010000000101100", "0101000001010100", "0101101010101101", "01010000101010110",
  "0100000011101111", "1100000000110000", "01010000101011001", "0101000011010010",
  "110000001010011", "01010010010000100", "0101000000001100", "1100000001101101",
  "01010010010001110", "0001100011010001", "0100000010001010", "11000000011101011",
  "0101100000100", "1100001101111101", "01011010101000110", "0101001001101111",
  "000110001001000", "0100000010000001", "0001100011001001", "010100001100010",
  "01010010111010011"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true false (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block039
