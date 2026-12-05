module

public import DiskCovering.N27.Lower.B17.Area.Block000.Data
meta import DiskCovering.N27.Lower.B17.Area.Block000.Data
public import DiskCovering.N27.Lower.Area.HermitianBlock
meta import DiskCovering.N27.Lower.Area.HermitianBlock

@[expose] public section

namespace DiskCovering.N27.Area.Signed17.Block000

theorem accepted : HermitianRows.accepts payload keys = true := by native_decide
def certified : HermitianRows.Block := HermitianRows.checked payload keys accepted
theorem original_keys : certified.val.map Prod.fst = keys := HermitianRows.accepted_keys payload keys accepted

end DiskCovering.N27.Area.Signed17.Block000
