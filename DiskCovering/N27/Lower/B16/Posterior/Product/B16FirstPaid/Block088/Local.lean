module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active068
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active069
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block088.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 68 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active068.cached (address%32) key
  | 69 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active069.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block088.Local
