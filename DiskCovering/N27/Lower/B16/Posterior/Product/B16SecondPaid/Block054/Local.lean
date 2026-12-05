module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active109
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active110
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block054.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 69 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active109.cached (address%32) key
  | 70 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active110.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block054.Local
