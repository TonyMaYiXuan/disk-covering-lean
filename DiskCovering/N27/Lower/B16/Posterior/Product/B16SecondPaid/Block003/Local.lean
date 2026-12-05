module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active021
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active022
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active023
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active024
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block003.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 12 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active021.cached (address%32) key
  | 13 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active022.cached (address%32) key
  | 14 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active023.cached (address%32) key
  | 15 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active024.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block003.Local
