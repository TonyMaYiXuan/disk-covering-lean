module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active002
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active003
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block003.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 2 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active002.cached (address%32) key
  | 3 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active003.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block003.Local
