module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block056
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1001000000000010", "1000110101101000", "10000101111010110", "001000110011100",
  "1000001101011010", "10001101111110000", "1000111111101110", "1011100000011100",
  "1001000000011010", "111000000101000", "100000010000110", "1011100000111100",
  "1001000101011011", "101111010101001", "10111101000000111", "1000000101111101",
  "1011000001110011", "10111100010111001", "1000010011111111", "1011100000001101",
  "10111101010000011", "1010010101000001", "10100101001111", "10101100110011101",
  "100101010001000", "10101100000110", "101110011101100", "1000001010010",
  "100000110100000", "1001000100010110", "1011110000101100", "1000010001000010",
  "1010000101100000", "101101000111110", "1010110011011100", "1010010101110010"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block056
