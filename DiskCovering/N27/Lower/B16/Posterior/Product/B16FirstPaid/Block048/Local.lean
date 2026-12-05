module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active039
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active040
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block048.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 39 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active039.cached (address%32) key
  | 40 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active040.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block048.Local
