module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active163
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active164
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block128.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 123 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active163.cached (address%32) key
  | 124 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active164.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block128.Local
