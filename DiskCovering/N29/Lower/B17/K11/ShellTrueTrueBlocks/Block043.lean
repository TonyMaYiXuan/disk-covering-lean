module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block043
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000010111111110", "1000110110110100", "10000100100100010", "101100010111000",
  "111010010001110", "10000100101000100", "1011111001101010", "1001000101100000",
  "10000100101001110", "101010010011100", "1000001101100010", "10000011011111000",
  "1011100001011110", "101011001001100", "10111000100100010", "101100010001000",
  "10111001010110", "1011100001010100", "1000110111110010", "1011000001111000",
  "10111000110101110", "1011000101000100", "10000101001010", "1001000100000000",
  "1000010011101100", "1011000101010010", "10000101100011000", "1010110011100110",
  "1000010101101100", "10100101011011010", "1000001100001000", "1010100100100110",
  "10101100110001100", "1001000000010010", "1011100000110000", "10111001111000110"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block043
