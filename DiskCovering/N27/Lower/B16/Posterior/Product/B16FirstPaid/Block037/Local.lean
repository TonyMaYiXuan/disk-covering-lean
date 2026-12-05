module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active031
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active032
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block037.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 31 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active031.cached (address%32) key
  | 32 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active032.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block037.Local
