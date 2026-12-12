module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.IndexData
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.IndexData
import DiskCovering.N27.Lower.B17.Posterior.Product.Bundle00
meta import DiskCovering.N27.Lower.B17.Posterior.Product.Bundle00

@[expose] public section

namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight

private theorem checked :
    DiskCovering.N27.Lower.B17.Posterior.Product.B17AddressCheck.check 2994 address indices thinWords (PhaseClosure.B17ProductFinite.word 8) = true :=
  by native_decide

theorem lookupAt_checked (i : Fin 2994) : lookupAt i = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17AddressCheck.at_of_check checked i

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight
