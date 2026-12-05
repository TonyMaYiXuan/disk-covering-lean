module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17EightLookup.Group000
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17EightLookup.Group001
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17EightLookup.Group002
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17EightLookup.Group003
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17EightLookup.Group004
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17EightLookup.Group005

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17EightLookup

theorem valid : Ranges.Valid DiskCovering.N27.Posterior.Product.B17Eight.lookupAt 0 2994 :=
  (Ranges.append (Ranges.append DiskCovering.N27.Posterior.Product.B17EightLookup.Group000.valid (Ranges.append DiskCovering.N27.Posterior.Product.B17EightLookup.Group001.valid DiskCovering.N27.Posterior.Product.B17EightLookup.Group002.valid)) (Ranges.append DiskCovering.N27.Posterior.Product.B17EightLookup.Group003.valid (Ranges.append DiskCovering.N27.Posterior.Product.B17EightLookup.Group004.valid DiskCovering.N27.Posterior.Product.B17EightLookup.Group005.valid)))

theorem each (i : Fin 2994) : DiskCovering.N27.Posterior.Product.B17Eight.lookupAt i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Posterior.Product.B17EightLookup
