module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active050
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active051
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block063.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 50 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active050.cached (address%32) key
  | 51 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active051.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block063.Local
