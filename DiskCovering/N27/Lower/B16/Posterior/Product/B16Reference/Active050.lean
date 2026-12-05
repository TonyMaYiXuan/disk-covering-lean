module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active050.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active050.Data
public import DiskCovering.N27.Lower.B16.Posterior.Active.Block050
meta import DiskCovering.N27.Lower.B16.Posterior.Active.Block050

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Reference.Active050

theorem matched : B16PaidRefs.binds refs DiskCovering.N27.Posterior.B16.Active.Block050.code = true := by native_decide

def certified : B16PaidRefs.Group := B16PaidRefs.certified refs DiskCovering.N27.Posterior.B16.Active.Block050.code DiskCovering.N27.Posterior.B16.Active.Block050.keys DiskCovering.N27.Posterior.B16.Active.Block050.accepted matched

def cached := B16PaidRefs.seal certified

end DiskCovering.N27.Posterior.Product.B16Reference.Active050
