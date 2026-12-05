module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active023
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active024
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block027.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 23 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active023.cached (address%32) key
  | 24 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active024.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block027.Local
