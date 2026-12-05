module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active011
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active012
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block012.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 11 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active011.cached (address%32) key
  | 12 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active012.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block012.Local
