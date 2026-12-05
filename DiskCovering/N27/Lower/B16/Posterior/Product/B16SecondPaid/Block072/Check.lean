module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block072.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block072.Data
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidMap
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidMap
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block072.Local
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block072.Local

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block072

theorem accepted : rows.all (B16PaidMap.verify Local.lookup) = true := by native_decide

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block072
