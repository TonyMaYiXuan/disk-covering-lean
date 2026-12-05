module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active094.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active094.Data
public import DiskCovering.N27.Lower.B16.Posterior.Active.Block094
meta import DiskCovering.N27.Lower.B16.Posterior.Active.Block094

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Reference.Active094

theorem matched : B16PaidRefs.binds refs DiskCovering.N27.Posterior.B16.Active.Block094.code = true := by native_decide

def certified : B16PaidRefs.Group := B16PaidRefs.certified refs DiskCovering.N27.Posterior.B16.Active.Block094.code DiskCovering.N27.Posterior.B16.Active.Block094.keys DiskCovering.N27.Posterior.B16.Active.Block094.accepted matched

def cached := B16PaidRefs.seal certified

end DiskCovering.N27.Posterior.Product.B16Reference.Active094
