module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active104
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active105
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block046.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 64 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active104.cached (address%32) key
  | 65 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active105.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block046.Local
