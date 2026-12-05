module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active046.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active046.Data
public import DiskCovering.N27.Lower.B16.Posterior.Active.Block046
meta import DiskCovering.N27.Lower.B16.Posterior.Active.Block046

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Reference.Active046

theorem matched : B16PaidRefs.binds refs DiskCovering.N27.Posterior.B16.Active.Block046.code = true := by native_decide

def certified : B16PaidRefs.Group := B16PaidRefs.certified refs DiskCovering.N27.Posterior.B16.Active.Block046.code DiskCovering.N27.Posterior.B16.Active.Block046.keys DiskCovering.N27.Posterior.B16.Active.Block046.accepted matched

def cached := B16PaidRefs.seal certified

end DiskCovering.N27.Posterior.Product.B16Reference.Active046
