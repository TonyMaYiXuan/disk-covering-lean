module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active135.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active135.Data
public import DiskCovering.N27.Lower.B16.Posterior.Active.Block135
meta import DiskCovering.N27.Lower.B16.Posterior.Active.Block135

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Reference.Active135

theorem matched : B16PaidRefs.binds refs DiskCovering.N27.Posterior.B16.Active.Block135.code = true := by native_decide

def certified : B16PaidRefs.Group := B16PaidRefs.certified refs DiskCovering.N27.Posterior.B16.Active.Block135.code DiskCovering.N27.Posterior.B16.Active.Block135.keys DiskCovering.N27.Posterior.B16.Active.Block135.accepted matched

def cached := B16PaidRefs.seal certified

end DiskCovering.N27.Posterior.Product.B16Reference.Active135
