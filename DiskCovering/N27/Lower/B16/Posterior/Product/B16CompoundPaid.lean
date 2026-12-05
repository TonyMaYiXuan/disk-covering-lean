module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs
public import DiskCovering.N27.Lower.B16.PhaseClosure.CompactOrdinaryCompound

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16PaidRefs

open Residual PhaseClosure

def compound : Cached := cache ⟨b16CompoundReference,CompactOrdinaryCompound.excluded⟩

end DiskCovering.N27.Posterior.Product.B16PaidRefs
