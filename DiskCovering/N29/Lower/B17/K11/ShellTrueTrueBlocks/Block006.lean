module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block006
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1011100010111", "1110100101100", "001100011", "1011010001001",
  "1011100011110", "1000010110011010", "10100100000", "10001101101111110",
  "1000000000100", "1000010011001010", "10100101011010000", "1000010010001110",
  "1011110001001100", "10101100100000010", "100001000111000", "1000010000101110",
  "10000100100001100", "1011100000100011", "1011110111000001", "10111101011000111",
  "1001000100101101", "10101101110011", "10111101000001001", "1000110111011111",
  "1011100011011101", "10000101100010011", "110000010001001", "1011100010101111",
  "10110000011010101", "1000010001100000", "111000000000110", "1000010011100100",
  "1011010001010010", "100011011110000", "10110000011011110", "1011110000111100",
  "1000001100110010", "10110100010001000", "111010010000110", "1110000001000100",
  "100000110001010"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block006
