module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active086.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active086.Data
public import DiskCovering.N27.Lower.B16.Posterior.Active.Block086
meta import DiskCovering.N27.Lower.B16.Posterior.Active.Block086

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Reference.Active086

theorem matched : B16PaidRefs.binds refs DiskCovering.N27.Posterior.B16.Active.Block086.code = true := by native_decide

def certified : B16PaidRefs.Group := B16PaidRefs.certified refs DiskCovering.N27.Posterior.B16.Active.Block086.code DiskCovering.N27.Posterior.B16.Active.Block086.keys DiskCovering.N27.Posterior.B16.Active.Block086.accepted matched

def cached := B16PaidRefs.seal certified

end DiskCovering.N27.Posterior.Product.B16Reference.Active086
