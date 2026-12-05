module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active159
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active160
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block122.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 119 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active159.cached (address%32) key
  | 120 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active160.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block122.Local
