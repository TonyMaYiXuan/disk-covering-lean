module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active125
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active126
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active127
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active128
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block101.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 112 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active125.cached (address%32) key
  | 113 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active126.cached (address%32) key
  | 114 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active127.cached (address%32) key
  | 115 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active128.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block101.Local
