module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active116
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active117
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active119
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active120
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block100.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 108 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active116.cached (address%32) key
  | 109 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active117.cached (address%32) key
  | 110 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active119.cached (address%32) key
  | 111 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active120.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block100.Local
