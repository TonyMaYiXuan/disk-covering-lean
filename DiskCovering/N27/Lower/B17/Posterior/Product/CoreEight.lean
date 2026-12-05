module

public import DiskCovering.N27.Lower.B17.Posterior.Product.CoreEight.Group000
public import DiskCovering.N27.Lower.B17.Posterior.Product.CoreEight.Group001
public import DiskCovering.N27.Lower.B17.Posterior.Product.CoreEight.Group002

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.CoreEight

theorem valid : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 0 1320 :=
  (Ranges.append DiskCovering.N27.Posterior.Product.CoreEight.Group000.valid (Ranges.append DiskCovering.N27.Posterior.Product.CoreEight.Group001.valid DiskCovering.N27.Posterior.Product.CoreEight.Group002.valid))

theorem each (i : Fin 1320) : (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Posterior.Product.CoreEight
