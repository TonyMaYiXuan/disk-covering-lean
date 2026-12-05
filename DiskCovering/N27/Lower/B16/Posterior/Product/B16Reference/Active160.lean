module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active160.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active160.Data
public import DiskCovering.N27.Lower.B16.Posterior.Active.Block160
meta import DiskCovering.N27.Lower.B16.Posterior.Active.Block160

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Reference.Active160

theorem matched : B16PaidRefs.binds refs DiskCovering.N27.Posterior.B16.Active.Block160.code = true := by native_decide

def certified : B16PaidRefs.Group := B16PaidRefs.certified refs DiskCovering.N27.Posterior.B16.Active.Block160.code DiskCovering.N27.Posterior.B16.Active.Block160.keys DiskCovering.N27.Posterior.B16.Active.Block160.accepted matched

def cached := B16PaidRefs.seal certified

end DiskCovering.N27.Posterior.Product.B16Reference.Active160
