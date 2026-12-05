module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active027
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active028
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block032.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 27 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active027.cached (address%32) key
  | 28 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active028.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block032.Local
