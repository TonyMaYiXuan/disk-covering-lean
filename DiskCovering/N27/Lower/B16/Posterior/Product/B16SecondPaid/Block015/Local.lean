module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active077
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active078
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block015.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 37 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active077.cached (address%32) key
  | 38 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active078.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block015.Local
