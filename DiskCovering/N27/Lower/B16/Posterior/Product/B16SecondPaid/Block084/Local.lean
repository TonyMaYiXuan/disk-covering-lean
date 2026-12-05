module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active132
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active133
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block084.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 92 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active132.cached (address%32) key
  | 93 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active133.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block084.Local
