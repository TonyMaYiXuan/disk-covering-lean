module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active127
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active128
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block077.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 87 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active127.cached (address%32) key
  | 88 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active128.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block077.Local
