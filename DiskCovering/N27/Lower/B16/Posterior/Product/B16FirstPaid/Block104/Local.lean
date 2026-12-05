module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active144
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active146
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active147
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active152
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block104.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 124 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active144.cached (address%32) key
  | 125 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active146.cached (address%32) key
  | 126 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active147.cached (address%32) key
  | 127 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active152.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block104.Local
