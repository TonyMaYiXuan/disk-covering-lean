module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active131
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active132
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block083.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 91 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active131.cached (address%32) key
  | 92 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active132.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block083.Local
