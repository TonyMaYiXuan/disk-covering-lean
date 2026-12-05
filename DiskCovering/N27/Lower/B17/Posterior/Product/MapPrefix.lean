module

public import DiskCovering.N27.Lower.B17.Posterior.Product.MapPrefix.Group000
public import DiskCovering.N27.Lower.B17.Posterior.Product.MapPrefix.Group001
public import DiskCovering.N27.Lower.B17.Posterior.Product.MapPrefix.Group002
public import DiskCovering.N27.Lower.B17.Posterior.Product.MapPrefix.Group003
public import DiskCovering.N27.Lower.B17.Posterior.Product.MapPrefix.Group004
public import DiskCovering.N27.Lower.B17.Posterior.Product.MapPrefix.Group005

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.MapPrefix

theorem valid : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.prefixAt 0 3311 :=
  (Ranges.append (Ranges.append DiskCovering.N27.Posterior.Product.MapPrefix.Group000.valid (Ranges.append DiskCovering.N27.Posterior.Product.MapPrefix.Group001.valid DiskCovering.N27.Posterior.Product.MapPrefix.Group002.valid)) (Ranges.append DiskCovering.N27.Posterior.Product.MapPrefix.Group003.valid (Ranges.append DiskCovering.N27.Posterior.Product.MapPrefix.Group004.valid DiskCovering.N27.Posterior.Product.MapPrefix.Group005.valid)))

theorem each (i : Fin 3311) : DiskCovering.N27.Posterior.Product.MapInputs.prefixAt i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Posterior.Product.MapPrefix
