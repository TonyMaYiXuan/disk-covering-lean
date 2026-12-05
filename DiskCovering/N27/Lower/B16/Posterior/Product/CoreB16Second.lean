module

public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16Second.Group000
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16Second.Group001
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16Second.Group002
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16Second.Group003
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16Second.Group004
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16Second.Group005
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16Second.Group006
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16Second.Group007
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16Second.Group008
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16Second.Group009
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16Second.Group010
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16Second.Group011
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16Second.Group012
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16Second.Group013

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.CoreB16Second

theorem valid : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.second) 0 8008 :=
  (Ranges.append (Ranges.append (Ranges.append DiskCovering.N27.Posterior.Product.CoreB16Second.Group000.valid (Ranges.append DiskCovering.N27.Posterior.Product.CoreB16Second.Group001.valid DiskCovering.N27.Posterior.Product.CoreB16Second.Group002.valid)) (Ranges.append (Ranges.append DiskCovering.N27.Posterior.Product.CoreB16Second.Group003.valid DiskCovering.N27.Posterior.Product.CoreB16Second.Group004.valid) (Ranges.append DiskCovering.N27.Posterior.Product.CoreB16Second.Group005.valid DiskCovering.N27.Posterior.Product.CoreB16Second.Group006.valid))) (Ranges.append (Ranges.append DiskCovering.N27.Posterior.Product.CoreB16Second.Group007.valid (Ranges.append DiskCovering.N27.Posterior.Product.CoreB16Second.Group008.valid DiskCovering.N27.Posterior.Product.CoreB16Second.Group009.valid)) (Ranges.append (Ranges.append DiskCovering.N27.Posterior.Product.CoreB16Second.Group010.valid DiskCovering.N27.Posterior.Product.CoreB16Second.Group011.valid) (Ranges.append DiskCovering.N27.Posterior.Product.CoreB16Second.Group012.valid DiskCovering.N27.Posterior.Product.CoreB16Second.Group013.valid))))

theorem each (i : Fin 8008) : (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.second) i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Posterior.Product.CoreB16Second
