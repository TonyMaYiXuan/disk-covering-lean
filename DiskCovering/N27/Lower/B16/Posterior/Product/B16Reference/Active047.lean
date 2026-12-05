module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active047.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active047.Data
public import DiskCovering.N27.Lower.B16.Posterior.Active.Block047
meta import DiskCovering.N27.Lower.B16.Posterior.Active.Block047

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Reference.Active047

theorem matched : B16PaidRefs.binds refs DiskCovering.N27.Posterior.B16.Active.Block047.code = true := by native_decide

def certified : B16PaidRefs.Group := B16PaidRefs.certified refs DiskCovering.N27.Posterior.B16.Active.Block047.code DiskCovering.N27.Posterior.B16.Active.Block047.keys DiskCovering.N27.Posterior.B16.Active.Block047.accepted matched

def cached := B16PaidRefs.seal certified

end DiskCovering.N27.Posterior.Product.B16Reference.Active047
