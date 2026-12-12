module

public import DiskCovering.N13.Lower.Residual.Search.GlobalSearch
meta import DiskCovering.N13.Lower.Residual.Search.GlobalSearch

public section

namespace DiskCovering.N13.Lower.Residual.CheckedSearch.GlobalSearch
open Search.GlobalSearch (checkFamily)

set_option maxRecDepth 100000 in
theorem family12_checked : checkFamily 12 = true := by native_decide

end DiskCovering.N13.Lower.Residual.CheckedSearch.GlobalSearch
