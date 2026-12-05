module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active161
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active162
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block125.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 121 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active161.cached (address%32) key
  | 122 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active162.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block125.Local
