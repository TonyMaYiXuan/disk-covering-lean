module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block037
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010111111100", "1000110110110010", "10000100100100000", "1000110110100110",
  "111010010001100", "10000100101000010", "1011111001101000", "1000010110000110",
  "10000100101001100", "101010010011010", "1000001101100000", "1010110011111110",
  "1011100001011100", "101011001001010", "10111000100100000", "1010100100101110",
  "10111001010100", "1011100001010010", "1000110111110000", "1010101110",
  "10111000110101100", "1011000101000010", "10000101001000", "10000101111101110",
  "1000010011101010", "1011000101010000", "10111100010110110", "1010110011100100",
  "1000010101101010", "10100101011011000", "001000110010110", "1010100100100100",
  "10101100110001010", "1001000000010000", "1001000111010110", "10111001111000100"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block037
