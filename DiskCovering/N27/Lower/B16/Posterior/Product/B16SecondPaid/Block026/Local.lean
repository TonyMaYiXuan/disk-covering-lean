module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active087
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active088
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block026.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 47 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active087.cached (address%32) key
  | 48 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active088.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block026.Local
