module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active047
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block057.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 47 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active047.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block057.Local
