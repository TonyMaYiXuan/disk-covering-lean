module

public import DiskCovering.N29.Lower.Classification.AnnularPriceRun
meta import DiskCovering.N29.Lower.Classification.AnnularPriceRun

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.AnnularPrice
open Exact.Interval

theorem physical_cell : leaf price17 ⟨399/100,401/100⟩ ⟨399/100,401/100⟩ ⟨195/1000,205/1000⟩=true := by native_decide
theorem physical_fifteen_cell : leaf price15 ⟨399/100,401/100⟩ ⟨399/100,401/100⟩ ⟨195/1000,205/1000⟩=true := by native_decide
theorem single_fifteen_checked : singleRun rate15 single15 ⟨0,22/7⟩ 22=true := by native_decide
theorem single_checked : singleRun rate17 single17 ⟨0,22/7⟩ 22=true := by native_decide

end DiskCovering.N29.Lower.Classification.AnnularPrice
