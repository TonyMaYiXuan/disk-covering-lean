module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active042
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active043
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block052.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 42 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active042.cached (address%32) key
  | 43 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active043.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block052.Local
