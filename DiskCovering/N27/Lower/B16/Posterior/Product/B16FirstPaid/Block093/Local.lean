module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active082
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active083
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active085
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active086
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block093.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 80 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active082.cached (address%32) key
  | 81 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active083.cached (address%32) key
  | 82 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active085.cached (address%32) key
  | 83 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active086.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block093.Local
