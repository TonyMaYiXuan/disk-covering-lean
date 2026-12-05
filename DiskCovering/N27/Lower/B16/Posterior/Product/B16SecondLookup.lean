module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondLookup.Group000
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondLookup.Group001
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondLookup.Group002
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondLookup.Group003
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondLookup.Group004
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondLookup.Group005
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondLookup.Group006
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondLookup.Group007
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondLookup.Group008
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondLookup.Group009

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondLookup

theorem valid : Ranges.Valid DiskCovering.N27.Posterior.Product.B16Second.lookup 0 5326 :=
  (Ranges.append (Ranges.append (Ranges.append DiskCovering.N27.Posterior.Product.B16SecondLookup.Group000.valid DiskCovering.N27.Posterior.Product.B16SecondLookup.Group001.valid) (Ranges.append DiskCovering.N27.Posterior.Product.B16SecondLookup.Group002.valid (Ranges.append DiskCovering.N27.Posterior.Product.B16SecondLookup.Group003.valid DiskCovering.N27.Posterior.Product.B16SecondLookup.Group004.valid))) (Ranges.append (Ranges.append DiskCovering.N27.Posterior.Product.B16SecondLookup.Group005.valid DiskCovering.N27.Posterior.Product.B16SecondLookup.Group006.valid) (Ranges.append DiskCovering.N27.Posterior.Product.B16SecondLookup.Group007.valid (Ranges.append DiskCovering.N27.Posterior.Product.B16SecondLookup.Group008.valid DiskCovering.N27.Posterior.Product.B16SecondLookup.Group009.valid))))

theorem each (i : Fin 5326) : DiskCovering.N27.Posterior.Product.B16Second.lookup i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Posterior.Product.B16SecondLookup
