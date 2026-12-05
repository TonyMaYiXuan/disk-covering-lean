module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SparseRings.Block013.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SparseRings.Block013.Data
public import DiskCovering.N27.Lower.B16.Area.Block013
meta import DiskCovering.N27.Lower.B16.Area.Block013

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SparseRings.Block013

open B16Sparse

theorem ok : binds (takeRows DiskCovering.N27.Area.Signed16.Block013.certified) rows = true := by native_decide

def entries := checkedLayouts (takeRows DiskCovering.N27.Area.Signed16.Block013.certified) rows ok

end DiskCovering.N27.Posterior.Product.B16SparseRings.Block013
