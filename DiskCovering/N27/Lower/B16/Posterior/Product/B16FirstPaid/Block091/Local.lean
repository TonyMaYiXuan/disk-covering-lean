module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active074
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active075
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active076
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active077
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block091.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 73 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active074.cached (address%32) key
  | 74 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active075.cached (address%32) key
  | 75 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active076.cached (address%32) key
  | 76 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active077.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block091.Local
