module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active103.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active103.Data
public import DiskCovering.N27.Lower.B16.Posterior.Active.Block103
meta import DiskCovering.N27.Lower.B16.Posterior.Active.Block103

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Reference.Active103

theorem matched : B16PaidRefs.binds refs DiskCovering.N27.Posterior.B16.Active.Block103.code = true := by native_decide

def certified : B16PaidRefs.Group := B16PaidRefs.certified refs DiskCovering.N27.Posterior.B16.Active.Block103.code DiskCovering.N27.Posterior.B16.Active.Block103.keys DiskCovering.N27.Posterior.B16.Active.Block103.accepted matched

def cached := B16PaidRefs.seal certified

end DiskCovering.N27.Posterior.Product.B16Reference.Active103
