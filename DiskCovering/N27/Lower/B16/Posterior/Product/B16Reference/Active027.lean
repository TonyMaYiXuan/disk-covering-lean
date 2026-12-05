module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active027.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active027.Data
public import DiskCovering.N27.Lower.B16.Posterior.Active.Block027
meta import DiskCovering.N27.Lower.B16.Posterior.Active.Block027

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Reference.Active027

theorem matched : B16PaidRefs.binds refs DiskCovering.N27.Posterior.B16.Active.Block027.code = true := by native_decide

def certified : B16PaidRefs.Group := B16PaidRefs.certified refs DiskCovering.N27.Posterior.B16.Active.Block027.code DiskCovering.N27.Posterior.B16.Active.Block027.keys DiskCovering.N27.Posterior.B16.Active.Block027.accepted matched

def cached := B16PaidRefs.seal certified

end DiskCovering.N27.Posterior.Product.B16Reference.Active027
