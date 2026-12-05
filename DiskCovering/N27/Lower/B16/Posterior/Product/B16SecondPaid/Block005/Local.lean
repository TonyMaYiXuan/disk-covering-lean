module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active031
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active032
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active034
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active035
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block005.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 20 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active031.cached (address%32) key
  | 21 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active032.cached (address%32) key
  | 22 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active034.cached (address%32) key
  | 23 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active035.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block005.Local
