module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.IndexData
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.IndexData
import DiskCovering.N27.Lower.B17.Posterior.Product.B17AddressCheck
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17AddressCheck

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Nine

private theorem checked :
    B17AddressCheck.check 17551 address indices thinWords (PhaseClosure.B17ProductFinite.word 9) = true :=
  by native_decide

theorem lookupAt_checked (i : Fin 17551) : lookupAt i = true :=
  B17AddressCheck.at_of_check checked i

end DiskCovering.N27.Posterior.Product.B17Nine
