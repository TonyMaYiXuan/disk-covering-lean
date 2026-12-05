module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active107
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active108
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active109
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active110
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block098.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 100 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active107.cached (address%32) key
  | 101 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active108.cached (address%32) key
  | 102 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active109.cached (address%32) key
  | 103 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active110.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block098.Local
