module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active167
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active168
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondPaid.Block133.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  match address/32 with
  | 127 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active167.cached (address%32) key
  | 128 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active168.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B16SecondPaid.Block133.Local
