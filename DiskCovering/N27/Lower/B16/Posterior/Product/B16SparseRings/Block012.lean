module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SparseRings.Block012.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SparseRings.Block012.Data
public import DiskCovering.N27.Lower.B16.Area.Block012
meta import DiskCovering.N27.Lower.B16.Area.Block012

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SparseRings.Block012

open B16Sparse

theorem ok : binds (takeRows DiskCovering.N27.Area.Signed16.Block012.certified) rows = true := by native_decide

def entries := checkedLayouts (takeRows DiskCovering.N27.Area.Signed16.Block012.certified) rows ok

end DiskCovering.N27.Posterior.Product.B16SparseRings.Block012
