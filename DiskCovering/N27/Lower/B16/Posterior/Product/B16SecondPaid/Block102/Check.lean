module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block102.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block102.Data
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidMap
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidMap
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block102.Local
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block102.Local

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block102

theorem accepted : rows.all (B16PaidMap.verify Local.lookup) = true := by native_decide

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block102
