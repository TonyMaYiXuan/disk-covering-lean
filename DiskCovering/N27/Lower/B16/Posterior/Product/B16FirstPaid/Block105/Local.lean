module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active155
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active156
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active157
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block105.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 128 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active155.cached (address%32) key
  | 129 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active156.cached (address%32) key
  | 130 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active157.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block105.Local
