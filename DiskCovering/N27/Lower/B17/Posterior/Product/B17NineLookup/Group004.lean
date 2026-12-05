module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.LookupCheck
public import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17NineLookup.Group004

theorem valid : Ranges.Valid DiskCovering.N27.Posterior.Product.B17Nine.lookupAt 2253 2829 :=
  fun i _ _ => B17Nine.lookupAt_checked i

end DiskCovering.N27.Posterior.Product.B17NineLookup.Group004
