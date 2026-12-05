module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active072
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active073
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block010.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 32 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active072.cached (address%32) key
  | 33 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active073.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block010.Local
