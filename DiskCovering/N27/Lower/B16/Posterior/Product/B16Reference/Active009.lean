module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active009.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active009.Data
public import DiskCovering.N27.Lower.B16.Posterior.Active.Block009
meta import DiskCovering.N27.Lower.B16.Posterior.Active.Block009

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Reference.Active009

theorem matched : B16PaidRefs.binds refs DiskCovering.N27.Posterior.B16.Active.Block009.code = true := by native_decide

def certified : B16PaidRefs.Group := B16PaidRefs.certified refs DiskCovering.N27.Posterior.B16.Active.Block009.code DiskCovering.N27.Posterior.B16.Active.Block009.keys DiskCovering.N27.Posterior.B16.Active.Block009.accepted matched

def cached := B16PaidRefs.seal certified

end DiskCovering.N27.Posterior.Product.B16Reference.Active009
