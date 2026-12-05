module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active136
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active137
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block089.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 96 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active136.cached (address%32) key
  | 97 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active137.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block089.Local
