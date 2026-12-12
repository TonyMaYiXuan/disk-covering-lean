module

public import DiskCovering.N29.Lower.Classification.AnnularPriceRun
meta import DiskCovering.N29.Lower.Classification.AnnularPriceRun

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar
def η : ℚ := 16/25
def single : ℚ := 353/500
theorem single_cap : DiskCovering.N29.Lower.Classification.AnnularPrice.singleRun η single ⟨0,22/7⟩ 22=true := by native_decide

end DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar
