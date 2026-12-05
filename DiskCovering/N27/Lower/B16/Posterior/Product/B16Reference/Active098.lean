module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active098.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active098.Data
public import DiskCovering.N27.Lower.B16.Posterior.Active.Block098
meta import DiskCovering.N27.Lower.B16.Posterior.Active.Block098

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Reference.Active098

theorem matched : B16PaidRefs.binds refs DiskCovering.N27.Posterior.B16.Active.Block098.code = true := by native_decide

def certified : B16PaidRefs.Group := B16PaidRefs.certified refs DiskCovering.N27.Posterior.B16.Active.Block098.code DiskCovering.N27.Posterior.B16.Active.Block098.keys DiskCovering.N27.Posterior.B16.Active.Block098.accepted matched

def cached := B16PaidRefs.seal certified

end DiskCovering.N27.Posterior.Product.B16Reference.Active098
