module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active166
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active167
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block132.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 126 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active166.cached (address%32) key
  | 127 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active167.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block132.Local
