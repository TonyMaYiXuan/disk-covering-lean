module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active128
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active129
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block079.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 88 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active128.cached (address%32) key
  | 89 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active129.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block079.Local
