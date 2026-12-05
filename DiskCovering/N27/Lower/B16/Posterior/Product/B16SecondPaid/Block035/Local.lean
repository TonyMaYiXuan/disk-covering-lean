module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active095
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active096
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block035.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 55 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active095.cached (address%32) key
  | 56 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active096.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block035.Local
