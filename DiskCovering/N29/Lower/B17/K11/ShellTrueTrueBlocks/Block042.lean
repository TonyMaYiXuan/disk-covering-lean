module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block042
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

/-- Binary path addresses (`'0'` = `false`, `'1'` = `true`, UTF-8 byte `49` = `'1'`). -/
def paths : List String := [
  "1000110110000", "001101", "1000010011010", "1011001010",
  "10010000010", "101110010111", "1110100110", "1111",
  "1100001", "0010010100011110", "1010100101111100", "10101100101000010",
  "100100011001000", "100011010011110", "10101100101011100", "1001000100110010",
  "100100001000000", "10101100110000110", "00110001000100", "101110011001010",
  "10000101110000000", "101111001101111", "1001000100001101", "10001101111111011",
  "1000001101101001", "1011000101011111", "1011111001001101", "1011110000001011",
  "1001000111011001", "10001101101110111", "1110100101001101", "110000010000011",
  "10111000011011001", "1000010111010100", "100001000001010", "1011111001000000",
  "101111000110110", "1001010101011100", "10000101111001010", "1000010011011000",
  "10000101000110", "10111001011000100", "1000110110101010", "1000010101001000",
  "1010111110"
]

theorem checked :
    paths.all (fun s => chartBranch scheduled .shell true true (s.toUTF8.data.toList.map (· == 49))) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.K11.ShellTrueTrueBlocks.Classification.SeventeenEleven.Domain.Block042
