module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active016
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active018
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active019
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active020
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block002.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 8 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active016.cached (address%32) key
  | 9 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active018.cached (address%32) key
  | 10 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active019.cached (address%32) key
  | 11 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active020.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block002.Local
