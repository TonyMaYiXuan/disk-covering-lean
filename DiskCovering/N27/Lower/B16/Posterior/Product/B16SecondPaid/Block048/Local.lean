module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active106
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active107
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block048.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 66 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active106.cached (address%32) key
  | 67 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active107.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block048.Local
