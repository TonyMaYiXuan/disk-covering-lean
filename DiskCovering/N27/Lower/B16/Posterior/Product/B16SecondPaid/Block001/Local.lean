module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active006
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active008
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active013
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active015
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block001.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 4 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active006.cached (address%32) key
  | 5 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active008.cached (address%32) key
  | 6 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active013.cached (address%32) key
  | 7 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active015.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block001.Local
