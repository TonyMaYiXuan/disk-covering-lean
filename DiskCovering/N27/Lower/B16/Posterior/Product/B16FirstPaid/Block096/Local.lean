module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active096
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active097
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active098
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active100
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block096.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 92 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active096.cached (address%32) key
  | 93 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active097.cached (address%32) key
  | 94 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active098.cached (address%32) key
  | 95 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active100.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block096.Local
