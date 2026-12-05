module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active086
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active087
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block025.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 46 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active086.cached (address%32) key
  | 47 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active087.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block025.Local
