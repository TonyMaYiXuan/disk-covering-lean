module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active131.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active131.Data
public import DiskCovering.N27.Lower.B16.Posterior.Active.Block131
meta import DiskCovering.N27.Lower.B16.Posterior.Active.Block131

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Reference.Active131

theorem matched : B16PaidRefs.binds refs DiskCovering.N27.Posterior.B16.Active.Block131.code = true := by native_decide

def certified : B16PaidRefs.Group := B16PaidRefs.certified refs DiskCovering.N27.Posterior.B16.Active.Block131.code DiskCovering.N27.Posterior.B16.Active.Block131.keys DiskCovering.N27.Posterior.B16.Active.Block131.accepted matched

def cached := B16PaidRefs.seal certified

end DiskCovering.N27.Posterior.Product.B16Reference.Active131
