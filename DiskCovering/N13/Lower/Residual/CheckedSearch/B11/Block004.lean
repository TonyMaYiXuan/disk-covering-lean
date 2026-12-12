module

public import DiskCovering.N13.Lower.Residual.Search.CheckedSearchPlan
meta import DiskCovering.N13.Lower.Residual.Search.CheckedSearchPlan

public section

namespace DiskCovering.N13.Lower.Residual.CheckedSearch.B11.GlobalSearch
open Search.GlobalSearch (checkFamilyBatch)

theorem family11_block004_checked : checkFamilyBatch 11 4 168 (some 42) = true := by
  native_decide

end DiskCovering.N13.Lower.Residual.CheckedSearch.B11.GlobalSearch
