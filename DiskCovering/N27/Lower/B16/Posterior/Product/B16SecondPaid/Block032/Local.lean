module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active092
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active093
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block032.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 52 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active092.cached (address%32) key
  | 53 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active093.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block032.Local
