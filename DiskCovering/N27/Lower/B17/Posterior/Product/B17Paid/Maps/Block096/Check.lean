module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Maps.Block096.Data
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Maps.Block096.Data
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Map
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Map
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Maps.Block096.Local
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Maps.Block096.Local

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block096

theorem complete : rows.length=24 ∧ (readMaps code).isSome=true ∧ rows.all (verify Local.lookup)=true := by
  native_decide

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block096
