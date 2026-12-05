module

public import DiskCovering.N27.Lower.B17.Posterior.Product.MapSuffix.Group000
public import DiskCovering.N27.Lower.B17.Posterior.Product.MapSuffix.Group001
public import DiskCovering.N27.Lower.B17.Posterior.Product.MapSuffix.Group002
public import DiskCovering.N27.Lower.B17.Posterior.Product.MapSuffix.Group003

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.MapSuffix

theorem valid : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.suffixAt 0 2253 :=
  (Ranges.append (Ranges.append DiskCovering.N27.Posterior.Product.MapSuffix.Group000.valid DiskCovering.N27.Posterior.Product.MapSuffix.Group001.valid) (Ranges.append DiskCovering.N27.Posterior.Product.MapSuffix.Group002.valid DiskCovering.N27.Posterior.Product.MapSuffix.Group003.valid))

theorem each (i : Fin 2253) : DiskCovering.N27.Posterior.Product.MapInputs.suffixAt i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Posterior.Product.MapSuffix
