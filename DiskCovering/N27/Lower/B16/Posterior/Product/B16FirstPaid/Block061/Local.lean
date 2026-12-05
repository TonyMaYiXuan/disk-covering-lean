module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active049
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active050
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block061.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 49 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active049.cached (address%32) key
  | 50 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active050.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block061.Local
