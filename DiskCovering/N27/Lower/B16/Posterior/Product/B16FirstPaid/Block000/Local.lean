module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Reference.Active000
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16CompoundPaid

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstPaid.Block000.Local

def lookup (address key : Nat) : Option B16PaidRefs.Cached :=
  if key=2245 then (if address=0 then some B16PaidRefs.compound else none) else
    match address/32 with
    | 0 => B16PaidRefs.get DiskCovering.N27.Posterior.Product.B16Reference.Active000.cached (address%32) key
    | _ => none

end DiskCovering.N27.Posterior.Product.B16FirstPaid.Block000.Local
