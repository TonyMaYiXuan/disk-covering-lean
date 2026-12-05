module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active150
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active151
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block108.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 110 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active150.cached (address%32) key
  | 111 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active151.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block108.Local
