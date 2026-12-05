module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine

@[expose] public section

namespace DiskCovering.N27.PhaseClosure.B17ProductFinite

open Classification

theorem eight_word_count : (SupportWordData.table 17 8).size = 2994 := by native_decide
theorem nine_word_count : (SupportWordData.table 17 9).size = 17551 := by native_decide

end DiskCovering.N27.PhaseClosure.B17ProductFinite
