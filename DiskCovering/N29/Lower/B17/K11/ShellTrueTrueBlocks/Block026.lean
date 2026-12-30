module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block026
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010011110000", "1011010001100110", "10000101110010100", "10100101000010",
  "1011100111001000", "10000101110011110", "1000001101110100", "1011000101100010",
  "10000101111100000", "101100000101110", "1011110101001100", "1001000101000010",
  "1000110100100101011", "1010000100011011", "10111101000000001011", "1010010101111111011",
  "1000010101100101011", "10111001011001011011", "1000010011111001011", "111010010101111011",
  "10111100011110101011", "1000111111100011011", "10100101001001011", "10101100100001111011",
  "101111011101110", "101000010111100", "10101100101001010", "1110100000010000",
  "1000010110111110", "1011100101101100", "1001000110000010", "1000001100100000",
  "10000100100101110", "1010110011101100", "1010100101100010", "0010010100110000"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block026
