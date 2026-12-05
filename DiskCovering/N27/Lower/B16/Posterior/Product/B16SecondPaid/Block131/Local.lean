module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active165
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active166
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block131.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 125 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active165.cached (address%32) key
  | 126 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active166.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block131.Local
