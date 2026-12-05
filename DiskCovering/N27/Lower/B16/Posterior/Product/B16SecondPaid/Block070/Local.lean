module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active121
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active122
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block070.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 81 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active121.cached (address%32) key
  | 82 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active122.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block070.Local
