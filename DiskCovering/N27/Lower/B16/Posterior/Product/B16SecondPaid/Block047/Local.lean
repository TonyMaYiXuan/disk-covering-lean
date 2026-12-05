module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active105
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active106
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block047.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 65 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active105.cached (address%32) key
  | 66 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active106.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block047.Local
