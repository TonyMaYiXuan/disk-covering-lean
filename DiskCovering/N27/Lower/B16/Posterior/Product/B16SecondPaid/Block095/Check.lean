module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block095.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block095.Data
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidMap
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidMap
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block095.Local
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block095.Local

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block095

theorem accepted : rows.all (B16PaidMap.verify Local.lookup) = true := by native_decide

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block095
