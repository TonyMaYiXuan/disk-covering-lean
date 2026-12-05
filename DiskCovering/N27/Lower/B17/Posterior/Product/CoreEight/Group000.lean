module

public import DiskCovering.N27.Lower.B17.Posterior.Product.CoreInput
meta import DiskCovering.N27.Lower.B17.Posterior.Product.CoreInput
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.CoreEight.Group000

private theorem part000 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 0 24 :=
  Ranges.ofCheck 0 24 (by native_decide)

private theorem part001 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 24 48 :=
  Ranges.ofCheck 24 24 (by native_decide)

private theorem part002 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 48 72 :=
  Ranges.ofCheck 48 24 (by native_decide)

private theorem part003 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 72 96 :=
  Ranges.ofCheck 72 24 (by native_decide)

private theorem part004 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 96 120 :=
  Ranges.ofCheck 96 24 (by native_decide)

private theorem part005 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 120 144 :=
  Ranges.ofCheck 120 24 (by native_decide)

private theorem part006 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 144 168 :=
  Ranges.ofCheck 144 24 (by native_decide)

private theorem part007 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 168 192 :=
  Ranges.ofCheck 168 24 (by native_decide)

private theorem part008 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 192 216 :=
  Ranges.ofCheck 192 24 (by native_decide)

private theorem part009 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 216 240 :=
  Ranges.ofCheck 216 24 (by native_decide)

private theorem part010 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 240 264 :=
  Ranges.ofCheck 240 24 (by native_decide)

private theorem part011 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 264 288 :=
  Ranges.ofCheck 264 24 (by native_decide)

private theorem part012 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 288 312 :=
  Ranges.ofCheck 288 24 (by native_decide)

private theorem part013 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 312 336 :=
  Ranges.ofCheck 312 24 (by native_decide)

private theorem part014 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 336 360 :=
  Ranges.ofCheck 336 24 (by native_decide)

private theorem part015 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 360 384 :=
  Ranges.ofCheck 360 24 (by native_decide)

private theorem part016 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 384 408 :=
  Ranges.ofCheck 384 24 (by native_decide)

private theorem part017 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 408 432 :=
  Ranges.ofCheck 408 24 (by native_decide)

theorem valid : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 0 432 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append part000 part001) (Ranges.append part002 part003)) (Ranges.append (Ranges.append part004 part005) (Ranges.append part006 (Ranges.append part007 part008)))) (Ranges.append (Ranges.append (Ranges.append part009 part010) (Ranges.append part011 part012)) (Ranges.append (Ranges.append part013 part014) (Ranges.append part015 (Ranges.append part016 part017)))))

end DiskCovering.N27.Posterior.Product.CoreEight.Group000
