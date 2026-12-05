module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active076.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active076.Data
public import DiskCovering.N27.Lower.B16.Posterior.Active.Block076
meta import DiskCovering.N27.Lower.B16.Posterior.Active.Block076

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Reference.Active076

theorem matched : B16PaidRefs.binds refs DiskCovering.N27.Posterior.B16.Active.Block076.code = true := by native_decide

def certified : B16PaidRefs.Group := B16PaidRefs.certified refs DiskCovering.N27.Posterior.B16.Active.Block076.code DiskCovering.N27.Posterior.B16.Active.Block076.keys DiskCovering.N27.Posterior.B16.Active.Block076.accepted matched

def cached := B16PaidRefs.seal certified

end DiskCovering.N27.Posterior.Product.B16Reference.Active076
