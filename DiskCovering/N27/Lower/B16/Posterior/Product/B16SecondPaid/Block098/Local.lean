module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active143
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active144
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block098.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 103 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active143.cached (address%32) key
  | 104 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active144.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block098.Local
