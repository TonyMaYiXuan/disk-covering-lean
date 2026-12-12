module

public import DiskCovering.N27.Lower.B16.Posterior.Product.SparseRings.Data.Part01
meta import DiskCovering.N27.Lower.B16.Posterior.Product.SparseRings.Data.Part01
public import DiskCovering.N27.Lower.B16.Area.Part01
meta import DiskCovering.N27.Lower.B16.Area.Part01

@[expose] public section

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.SparseRings.B16SparseRings.Block015
open Data.B16SparseRings.Block015 (rows)

open DiskCovering.N27.Lower.B16.Posterior.Product.B16Sparse

theorem ok : binds (takeRows Area.Signed16.Block015.certified) rows = true := by native_decide

def entries := checkedLayouts (takeRows Area.Signed16.Block015.certified) rows ok

end DiskCovering.N27.Lower.B16.Posterior.Product.SparseRings.B16SparseRings.Block015
end
