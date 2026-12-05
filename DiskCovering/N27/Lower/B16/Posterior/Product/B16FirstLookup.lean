module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstLookup.Group000
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstLookup.Group001

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstLookup

theorem valid : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 0 825 :=
  (Ranges.append DiskCovering.N27.Posterior.Product.B16FirstLookup.Group000.valid DiskCovering.N27.Posterior.Product.B16FirstLookup.Group001.valid)

theorem each (i : Fin 825) : DiskCovering.N27.Posterior.Product.B16First.lookup i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Posterior.Product.B16FirstLookup
