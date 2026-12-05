module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active103
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active104
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block045.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 63 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active103.cached (address%32) key
  | 64 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active104.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block045.Local
