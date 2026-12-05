module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active138
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active140
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active141
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active142
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block103.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 120 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active138.cached (address%32) key
  | 121 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active140.cached (address%32) key
  | 122 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active141.cached (address%32) key
  | 123 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active142.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block103.Local
