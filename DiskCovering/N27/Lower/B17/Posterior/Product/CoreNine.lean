module

public import DiskCovering.N27.Lower.B17.Posterior.Product.CoreNine.Group000
public import DiskCovering.N27.Lower.B17.Posterior.Product.CoreNine.Group001
public import DiskCovering.N27.Lower.B17.Posterior.Product.CoreNine.Group002
public import DiskCovering.N27.Lower.B17.Posterior.Product.CoreNine.Group003

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.CoreNine

theorem valid : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresNine) 0 2002 :=
  (Ranges.append (Ranges.append DiskCovering.N27.Posterior.Product.CoreNine.Group000.valid DiskCovering.N27.Posterior.Product.CoreNine.Group001.valid) (Ranges.append DiskCovering.N27.Posterior.Product.CoreNine.Group002.valid DiskCovering.N27.Posterior.Product.CoreNine.Group003.valid))

theorem each (i : Fin 2002) : (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresNine) i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Posterior.Product.CoreNine
