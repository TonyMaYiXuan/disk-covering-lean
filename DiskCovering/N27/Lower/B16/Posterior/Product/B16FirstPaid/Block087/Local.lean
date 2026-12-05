module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active067
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active068
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block087.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 67 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active067.cached (address%32) key
  | 68 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active068.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block087.Local
