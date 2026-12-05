module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active156
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active157
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block118.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 116 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active156.cached (address%32) key
  | 117 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active157.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block118.Local
