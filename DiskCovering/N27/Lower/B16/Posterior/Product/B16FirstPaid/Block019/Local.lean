module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active017
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active018
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block019.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 17 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active017.cached (address%32) key
  | 18 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active018.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block019.Local
