module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active125
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active126
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block074.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 85 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active125.cached (address%32) key
  | 86 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active126.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block074.Local
