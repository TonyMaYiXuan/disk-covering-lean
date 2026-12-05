module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active129
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active130
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active135
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active136
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block102.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 116 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active129.cached (address%32) key
  | 117 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active130.cached (address%32) key
  | 118 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active135.cached (address%32) key
  | 119 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active136.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block102.Local
