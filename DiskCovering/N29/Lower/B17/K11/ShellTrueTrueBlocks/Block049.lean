module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block049
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "0010010101101000", "1000110110110110", "10000100100100100", "101100010111010",
  "1000000100011000", "10000100101000110", "1011111001101100", "1001000101100010",
  "1000010110110000", "101010010011110", "1000001101100100", "10000011011111010",
  "0010010100111000", "101011001001110", "10111000100100100", "101100010001010",
  "1011110101111000", "1011100001010110", "1000110111110100", "1011000001111010",
  "10111001101000000", "1011000101000110", "10000101001100", "1001000100000010",
  "1000010011101110", "1011000101010100", "10000101100011010", "1010110110000",
  "1000010101101110", "10100101011011100", "1000001100001010", "1011110000000000",
  "10101100110001110", "1001000000010100", "1011100000110010", "10111100011111000"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block049
