module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active092
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active093
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active094
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active095
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block095.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 88 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active092.cached (address%32) key
  | 89 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active093.cached (address%32) key
  | 90 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active094.cached (address%32) key
  | 91 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active095.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block095.Local
