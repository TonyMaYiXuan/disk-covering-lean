module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active025
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active026
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block029.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 25 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active025.cached (address%32) key
  | 26 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active026.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block029.Local
