module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active053
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active054
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block068.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 53 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active053.cached (address%32) key
  | 54 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active054.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block068.Local
