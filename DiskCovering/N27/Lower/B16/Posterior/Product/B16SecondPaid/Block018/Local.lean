module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active080
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active081
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block018.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 40 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active080.cached (address%32) key
  | 41 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active081.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block018.Local
