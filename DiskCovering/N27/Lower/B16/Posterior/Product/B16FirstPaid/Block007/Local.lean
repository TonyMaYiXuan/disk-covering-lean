module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active006
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active007
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block007.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 6 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active006.cached (address%32) key
  | 7 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active007.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block007.Local
