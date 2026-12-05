module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active117
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active118
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block065.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 77 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active117.cached (address%32) key
  | 78 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active118.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block065.Local
