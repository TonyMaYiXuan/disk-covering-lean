module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active046
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active047
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active070
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active071
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block007.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 28 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active046.cached (address%32) key
  | 29 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active047.cached (address%32) key
  | 30 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active070.cached (address%32) key
  | 31 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active071.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block007.Local
