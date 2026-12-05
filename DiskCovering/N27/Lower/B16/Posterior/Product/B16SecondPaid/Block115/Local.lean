module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active154
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active155
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block115.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 114 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active154.cached (address%32) key
  | 115 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active155.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block115.Local
