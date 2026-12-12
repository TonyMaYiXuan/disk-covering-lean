module

public import DiskCovering.N13.Lower.Residual.Search.CheckedSearchPlan
meta import DiskCovering.N13.Lower.Residual.Search.CheckedSearchPlan

public section

namespace DiskCovering.N13.Lower.Residual.CheckedSearch.B9.GlobalSearch
open Search.GlobalSearch (checkFamilyBatch)

theorem family9_block025_checked : checkFamilyBatch 9 4 140 (some 5) = true := by
  native_decide

end DiskCovering.N13.Lower.Residual.CheckedSearch.B9.GlobalSearch
