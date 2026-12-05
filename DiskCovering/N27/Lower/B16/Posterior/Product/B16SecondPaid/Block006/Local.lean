module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active036
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active037
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active039
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active040
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block006.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 24 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active036.cached (address%32) key
  | 25 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active037.cached (address%32) key
  | 26 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active039.cached (address%32) key
  | 27 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active040.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block006.Local
