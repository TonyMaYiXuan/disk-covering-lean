module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active069
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active070
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active071
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active072
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block090.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 69 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active069.cached (address%32) key
  | 70 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active070.cached (address%32) key
  | 71 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active071.cached (address%32) key
  | 72 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active072.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block090.Local
