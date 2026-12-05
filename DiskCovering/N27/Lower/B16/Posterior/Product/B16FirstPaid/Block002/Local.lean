module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active001
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active002
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block002.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 1 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active001.cached (address%32) key
  | 2 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active002.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block002.Local
