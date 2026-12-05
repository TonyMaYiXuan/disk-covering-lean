module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active024
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active025
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block028.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 24 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active024.cached (address%32) key
  | 25 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active025.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block028.Local
