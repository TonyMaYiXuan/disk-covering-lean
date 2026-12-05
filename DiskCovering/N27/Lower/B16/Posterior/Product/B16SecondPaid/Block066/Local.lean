module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active118
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active119
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block066.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 78 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active118.cached (address%32) key
  | 79 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active119.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block066.Local
