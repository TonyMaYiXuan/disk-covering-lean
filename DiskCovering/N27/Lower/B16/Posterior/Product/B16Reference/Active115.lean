module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active115.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active115.Data
public import DiskCovering.N27.Lower.B16.Posterior.Active.Block115
meta import DiskCovering.N27.Lower.B16.Posterior.Active.Block115

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Reference.Active115

theorem matched : B16PaidRefs.binds refs DiskCovering.N27.Posterior.B16.Active.Block115.code = true := by native_decide

def certified : B16PaidRefs.Group := B16PaidRefs.certified refs DiskCovering.N27.Posterior.B16.Active.Block115.code DiskCovering.N27.Posterior.B16.Active.Block115.keys DiskCovering.N27.Posterior.B16.Active.Block115.accepted matched

def cached := B16PaidRefs.seal certified

end DiskCovering.N27.Posterior.Product.B16Reference.Active115
