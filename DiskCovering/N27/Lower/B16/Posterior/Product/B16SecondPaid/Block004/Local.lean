module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active025
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active028
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active029
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active030
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block004.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 16 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active025.cached (address%32) key
  | 17 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active028.cached (address%32) key
  | 18 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active029.cached (address%32) key
  | 19 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active030.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block004.Local
