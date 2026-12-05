module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block007.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block007.Data
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidMap
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidMap
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block007.Local
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block007.Local

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block007

theorem accepted : rows.all (B16PaidMap.verify Local.lookup) = true := by native_decide

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block007
