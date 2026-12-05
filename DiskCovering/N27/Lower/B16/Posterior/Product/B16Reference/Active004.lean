module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active004.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active004.Data
public import DiskCovering.N27.Lower.B16.Posterior.Active.Block004
meta import DiskCovering.N27.Lower.B16.Posterior.Active.Block004

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Reference.Active004

theorem matched : B16PaidRefs.binds refs DiskCovering.N27.Posterior.B16.Active.Block004.code = true := by native_decide

def certified : B16PaidRefs.Group := B16PaidRefs.certified refs DiskCovering.N27.Posterior.B16.Active.Block004.code DiskCovering.N27.Posterior.B16.Active.Block004.keys DiskCovering.N27.Posterior.B16.Active.Block004.accepted matched

def cached := B16PaidRefs.seal certified

end DiskCovering.N27.Posterior.Product.B16Reference.Active004
