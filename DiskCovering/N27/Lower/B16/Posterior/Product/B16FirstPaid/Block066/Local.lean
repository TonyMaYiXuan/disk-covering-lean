module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active052
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active053
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block066.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 52 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active052.cached (address%32) key
  | 53 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active053.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block066.Local
