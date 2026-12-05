module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Second.IndexCheck
public import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondLookup.Group004

theorem valid : Ranges.Valid DiskCovering.N27.Posterior.Product.B16Second.lookup 2111 2663 :=
  fun i _ _ => B16Second.lookup_checked i

end DiskCovering.N27.Posterior.Product.B16SecondLookup.Group004
