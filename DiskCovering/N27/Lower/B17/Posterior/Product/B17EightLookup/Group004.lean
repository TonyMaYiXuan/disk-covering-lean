module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.LookupCheck
public import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17EightLookup.Group004

theorem valid : Ranges.Valid DiskCovering.N27.Posterior.Product.B17Eight.lookupAt 1988 2491 :=
  fun i _ _ => B17Eight.lookupAt_checked i

end DiskCovering.N27.Posterior.Product.B17EightLookup.Group004
