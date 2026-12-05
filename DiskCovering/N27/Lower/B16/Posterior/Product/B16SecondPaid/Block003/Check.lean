module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block003.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block003.Data
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidMap
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidMap
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block003.Local
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block003.Local

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block003

theorem accepted : rows.all (B16PaidMap.verify Local.lookup) = true := by native_decide

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block003
