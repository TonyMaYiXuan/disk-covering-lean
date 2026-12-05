module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active010
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active011
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block011.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 10 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active010.cached (address%32) key
  | 11 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active011.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block011.Local
