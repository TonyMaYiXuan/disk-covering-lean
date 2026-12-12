module

public import DiskCovering.N29.Lower.B17.K10.Zero.CommonBlocks.Block000
public import DiskCovering.N29.Lower.B17.K10.Zero.CommonBlocks.Block001
public import DiskCovering.N29.Lower.B17.K10.Zero.CommonBlocks.Block002

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.Certified
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (checked word)
theorem rows (k : Row) : signedTest (word k) = true := by
  by_cases h0 : k.val < 320
  · exact at_slice CommonBlocks.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.Certified.Block000.checked k (by omega) h0
  by_cases h1 : k.val < 640
  · exact at_slice CommonBlocks.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.Certified.Block001.checked k (by omega) h1
  exact at_slice CommonBlocks.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.Certified.Block002.checked k (by omega) k.isLt
theorem paid (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) (gate : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i = 2) : signedTest i = true := by
  simpa only [inverse i gate] using rows (index i)
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.Certified
