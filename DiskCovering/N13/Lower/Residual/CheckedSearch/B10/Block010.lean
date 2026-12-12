module

public import DiskCovering.N13.Lower.Residual.Search.CheckedSearchPlan
meta import DiskCovering.N13.Lower.Residual.Search.CheckedSearchPlan

public section

namespace DiskCovering.N13.Lower.Residual.CheckedSearch.B10.GlobalSearch
open Search.GlobalSearch (checkFamilyBatch)

theorem family10_block010_checked : checkFamilyBatch 10 4 180 (some 18) = true := by
  native_decide

end DiskCovering.N13.Lower.Residual.CheckedSearch.B10.GlobalSearch
