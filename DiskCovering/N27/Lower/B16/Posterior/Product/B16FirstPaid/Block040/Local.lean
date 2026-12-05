module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active034
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block040.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 34 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active034.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block040.Local
