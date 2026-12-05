module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active000
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active002
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active004
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active005
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block000.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 0 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active000.cached (address%32) key
  | 1 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active002.cached (address%32) key
  | 2 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active004.cached (address%32) key
  | 3 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active005.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block000.Local
