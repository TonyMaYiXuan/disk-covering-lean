module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active111
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active112
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active113
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active115
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block099.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 104 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active111.cached (address%32) key
  | 105 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active112.cached (address%32) key
  | 106 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active113.cached (address%32) key
  | 107 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active115.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block099.Local
