module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active152
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active153
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block112.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 112 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active152.cached (address%32) key
  | 113 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active153.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block112.Local
