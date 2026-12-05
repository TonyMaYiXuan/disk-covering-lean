module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active038
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active039
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block047.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 38 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active038.cached (address%32) key
  | 39 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active039.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block047.Local
