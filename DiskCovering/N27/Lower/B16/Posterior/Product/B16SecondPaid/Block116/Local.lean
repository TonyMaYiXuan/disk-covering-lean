module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active155
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active156
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block116.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 115 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active155.cached (address%32) key
  | 116 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active156.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block116.Local
