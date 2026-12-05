module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active023.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active023.Data
public import DiskCovering.N27.Lower.B16.Posterior.Active.Block023
meta import DiskCovering.N27.Lower.B16.Posterior.Active.Block023

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Reference.Active023

theorem matched : B16PaidRefs.binds refs DiskCovering.N27.Posterior.B16.Active.Block023.code = true := by native_decide

def certified : B16PaidRefs.Group := B16PaidRefs.certified refs DiskCovering.N27.Posterior.B16.Active.Block023.code DiskCovering.N27.Posterior.B16.Active.Block023.keys DiskCovering.N27.Posterior.B16.Active.Block023.accepted matched

def cached := B16PaidRefs.seal certified

end DiskCovering.N27.Posterior.Product.B16Reference.Active023
