module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block074.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block074.Data
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidMap
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidMap
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block074.Local
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondPaid.Block074.Local

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block074

theorem accepted : rows.all (B16PaidMap.verify Local.lookup) = true := by native_decide

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block074
