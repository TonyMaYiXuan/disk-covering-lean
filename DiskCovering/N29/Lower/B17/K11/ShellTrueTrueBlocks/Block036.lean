module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block036
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000110101110", "00110001001", "10101001010", "1011110101101",
  "1010011", "100101000001", "10110011000", "0010010100011100",
  "1010100101111010", "10101100101000000", "101110011111110", "100011010011100",
  "10101100101011010", "1001000100110000", "1000110100101110", "10101100110000100",
  "00110001000010", "101110011001000", "10000100101100110", "101111001101101",
  "1001000100001011", "10001101111111001", "1011000000100111", "1011000101011101",
  "1011111001001011", "1011110000001001", "1001000101010111", "10001101101110101",
  "1110100101001011", "110000010000001", "10111000001010111", "1000010111010010",
  "100001000001000", "10101100111100110", "101111000110100", "1001010101011010",
  "10000101111001000", "001001000011110", "10000101000100", "10111001011000010",
  "1000110110101000", "1000010010111110", "1010111100"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block036
