module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active010.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active010.Data
public import DiskCovering.N27.Lower.B16.Posterior.Active.Block010
meta import DiskCovering.N27.Lower.B16.Posterior.Active.Block010

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Reference.Active010

theorem matched : B16PaidRefs.binds refs DiskCovering.N27.Posterior.B16.Active.Block010.code = true := by native_decide

def certified : B16PaidRefs.Group := B16PaidRefs.certified refs DiskCovering.N27.Posterior.B16.Active.Block010.code DiskCovering.N27.Posterior.B16.Active.Block010.keys DiskCovering.N27.Posterior.B16.Active.Block010.accepted matched

def cached := B16PaidRefs.seal certified

end DiskCovering.N27.Posterior.Product.B16Reference.Active010
