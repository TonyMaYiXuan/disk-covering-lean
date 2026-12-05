module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active082.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active082.Data
public import DiskCovering.N27.Lower.B16.Posterior.Active.Block082
meta import DiskCovering.N27.Lower.B16.Posterior.Active.Block082

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Reference.Active082

theorem matched : B16PaidRefs.binds refs DiskCovering.N27.Posterior.B16.Active.Block082.code = true := by native_decide

def certified : B16PaidRefs.Group := B16PaidRefs.certified refs DiskCovering.N27.Posterior.B16.Active.Block082.code DiskCovering.N27.Posterior.B16.Active.Block082.keys DiskCovering.N27.Posterior.B16.Active.Block082.accepted matched

def cached := B16PaidRefs.seal certified

end DiskCovering.N27.Posterior.Product.B16Reference.Active082
