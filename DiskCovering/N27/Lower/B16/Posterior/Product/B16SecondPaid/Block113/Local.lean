module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active153
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active154
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block113.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 113 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active153.cached (address%32) key
  | 114 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active154.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block113.Local
