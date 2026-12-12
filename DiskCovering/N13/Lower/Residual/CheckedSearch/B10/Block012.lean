module

public import DiskCovering.N13.Lower.Residual.Search.CheckedSearchPlan
meta import DiskCovering.N13.Lower.Residual.Search.CheckedSearchPlan

public section

namespace DiskCovering.N13.Lower.Residual.CheckedSearch.B10.GlobalSearch
open Search.GlobalSearch (checkFamilyBatch)

theorem family10_block012_checked : checkFamilyBatch 10 4 216 none = true := by
  native_decide

end DiskCovering.N13.Lower.Residual.CheckedSearch.B10.GlobalSearch
