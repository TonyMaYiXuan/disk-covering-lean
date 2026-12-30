module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block018
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1011010001011", "001001011000", "1110000001001", "100011000010",
  "100011111011", "0010011", "1000010110011110", "10100100100",
  "10010001011010010", "101110011111000", "1000010011001110", "10100101011010100",
  "100011011100010", "1000110100101000", "10101100100000110", "100001000111100",
  "100100000010010", "10000100101100000", "1011100000100111", "1011110111000101",
  "10000101101001011", "1011000000100001", "10101101110111", "10111101000001101",
  "100111110110011", "1001000101010001", "10000101100010111", "110000010001101",
  "10101001000011", "10111000001010001", "1000010001100100", "10000011001110010",
  "10101100111100000", "1011010001010110", "100011011110100", "10111100010101010",
  "001001000011000", "1000001100110110", "10110100010001100", "001001010000010",
  "1000010010111000", "100000110001110"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block018
