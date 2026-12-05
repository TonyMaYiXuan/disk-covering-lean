module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active119.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active119.Data
public import DiskCovering.N27.Lower.B16.Posterior.Active.Block119
meta import DiskCovering.N27.Lower.B16.Posterior.Active.Block119

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Reference.Active119

theorem matched : B16PaidRefs.binds refs DiskCovering.N27.Posterior.B16.Active.Block119.code = true := by native_decide

def certified : B16PaidRefs.Group := B16PaidRefs.certified refs DiskCovering.N27.Posterior.B16.Active.Block119.code DiskCovering.N27.Posterior.B16.Active.Block119.keys DiskCovering.N27.Posterior.B16.Active.Block119.accepted matched

def cached := B16PaidRefs.seal certified

end DiskCovering.N27.Posterior.Product.B16Reference.Active119
