module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active064
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active065
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block081.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 64 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active064.cached (address%32) key
  | 65 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active065.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block081.Local
