module

public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16First.Group000
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16First.Group001
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16First.Group002
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16First.Group003
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16First.Group004
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16First.Group005
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16First.Group006
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16First.Group007
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16First.Group008
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16First.Group009
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16First.Group010
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16First.Group011

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.CoreB16First

theorem valid : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 0 6435 :=
  (Ranges.append (Ranges.append (Ranges.append DiskCovering.N27.Posterior.Product.CoreB16First.Group000.valid (Ranges.append DiskCovering.N27.Posterior.Product.CoreB16First.Group001.valid DiskCovering.N27.Posterior.Product.CoreB16First.Group002.valid)) (Ranges.append DiskCovering.N27.Posterior.Product.CoreB16First.Group003.valid (Ranges.append DiskCovering.N27.Posterior.Product.CoreB16First.Group004.valid DiskCovering.N27.Posterior.Product.CoreB16First.Group005.valid))) (Ranges.append (Ranges.append DiskCovering.N27.Posterior.Product.CoreB16First.Group006.valid (Ranges.append DiskCovering.N27.Posterior.Product.CoreB16First.Group007.valid DiskCovering.N27.Posterior.Product.CoreB16First.Group008.valid)) (Ranges.append DiskCovering.N27.Posterior.Product.CoreB16First.Group009.valid (Ranges.append DiskCovering.N27.Posterior.Product.CoreB16First.Group010.valid DiskCovering.N27.Posterior.Product.CoreB16First.Group011.valid))))

theorem each (i : Fin 6435) : (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Posterior.Product.CoreB16First
