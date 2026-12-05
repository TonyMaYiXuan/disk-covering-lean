module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Context
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Context
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.CoreB16First.Group000

private theorem part000 : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 0 23 :=
  Ranges.ofCheck 0 23 (by native_decide)

private theorem part001 : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 23 47 :=
  Ranges.ofCheck 23 24 (by native_decide)

private theorem part002 : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 47 71 :=
  Ranges.ofCheck 47 24 (by native_decide)

private theorem part003 : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 71 95 :=
  Ranges.ofCheck 71 24 (by native_decide)

private theorem part004 : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 95 119 :=
  Ranges.ofCheck 95 24 (by native_decide)

private theorem part005 : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 119 143 :=
  Ranges.ofCheck 119 24 (by native_decide)

private theorem part006 : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 143 167 :=
  Ranges.ofCheck 143 24 (by native_decide)

private theorem part007 : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 167 191 :=
  Ranges.ofCheck 167 24 (by native_decide)

private theorem part008 : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 191 215 :=
  Ranges.ofCheck 191 24 (by native_decide)

private theorem part009 : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 215 239 :=
  Ranges.ofCheck 215 24 (by native_decide)

private theorem part010 : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 239 263 :=
  Ranges.ofCheck 239 24 (by native_decide)

private theorem part011 : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 263 287 :=
  Ranges.ofCheck 263 24 (by native_decide)

private theorem part012 : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 287 310 :=
  Ranges.ofCheck 287 23 (by native_decide)

private theorem part013 : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 310 334 :=
  Ranges.ofCheck 310 24 (by native_decide)

private theorem part014 : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 334 358 :=
  Ranges.ofCheck 334 24 (by native_decide)

private theorem part015 : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 358 382 :=
  Ranges.ofCheck 358 24 (by native_decide)

private theorem part016 : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 382 406 :=
  Ranges.ofCheck 382 24 (by native_decide)

private theorem part017 : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 406 430 :=
  Ranges.ofCheck 406 24 (by native_decide)

private theorem part018 : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 430 454 :=
  Ranges.ofCheck 430 24 (by native_decide)

private theorem part019 : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 454 478 :=
  Ranges.ofCheck 454 24 (by native_decide)

private theorem part020 : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 478 502 :=
  Ranges.ofCheck 478 24 (by native_decide)

private theorem part021 : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 502 526 :=
  Ranges.ofCheck 502 24 (by native_decide)

theorem valid : Ranges.Valid (DiskCovering.N27.Posterior.Product.B16Context.coreAt DiskCovering.N27.Posterior.Product.B16Context.first) 0 526 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append part000 part001) (Ranges.append part002 (Ranges.append part003 part004))) (Ranges.append (Ranges.append part005 (Ranges.append part006 part007)) (Ranges.append part008 (Ranges.append part009 part010)))) (Ranges.append (Ranges.append (Ranges.append part011 part012) (Ranges.append part013 (Ranges.append part014 part015))) (Ranges.append (Ranges.append part016 (Ranges.append part017 part018)) (Ranges.append part019 (Ranges.append part020 part021)))))

end DiskCovering.N27.Posterior.Product.CoreB16First.Group000
