module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active087
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active089
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active090
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active091
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block094.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 84 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active087.cached (address%32) key
  | 85 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active089.cached (address%32) key
  | 86 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active090.cached (address%32) key
  | 87 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active091.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block094.Local
