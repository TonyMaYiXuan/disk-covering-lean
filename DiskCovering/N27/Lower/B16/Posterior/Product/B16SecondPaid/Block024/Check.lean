module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block024.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block024.Data
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidMap
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidMap
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block024.Local
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block024.Local

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block024

theorem accepted : rows.all (B16PaidMap.verify Local.lookup) = true := by native_decide

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block024
