module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active055
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active056
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block071.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 55 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active055.cached (address%32) key
  | 56 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active056.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block071.Local
