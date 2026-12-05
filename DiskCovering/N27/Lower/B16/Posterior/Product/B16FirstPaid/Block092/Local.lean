module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active077
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active079
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active080
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active081
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block092.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 76 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active077.cached (address%32) key
  | 77 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active079.cached (address%32) key
  | 78 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active080.cached (address%32) key
  | 79 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active081.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block092.Local
