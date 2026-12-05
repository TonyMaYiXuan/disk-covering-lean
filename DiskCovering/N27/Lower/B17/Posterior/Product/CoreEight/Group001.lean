module

public import DiskCovering.N27.Lower.B17.Posterior.Product.CoreInput
meta import DiskCovering.N27.Lower.B17.Posterior.Product.CoreInput
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.CoreEight.Group001

private theorem part018 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 432 456 :=
  Ranges.ofCheck 432 24 (by native_decide)

private theorem part019 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 456 480 :=
  Ranges.ofCheck 456 24 (by native_decide)

private theorem part020 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 480 504 :=
  Ranges.ofCheck 480 24 (by native_decide)

private theorem part021 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 504 528 :=
  Ranges.ofCheck 504 24 (by native_decide)

private theorem part022 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 528 552 :=
  Ranges.ofCheck 528 24 (by native_decide)

private theorem part023 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 552 576 :=
  Ranges.ofCheck 552 24 (by native_decide)

private theorem part024 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 576 600 :=
  Ranges.ofCheck 576 24 (by native_decide)

private theorem part025 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 600 624 :=
  Ranges.ofCheck 600 24 (by native_decide)

private theorem part026 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 624 648 :=
  Ranges.ofCheck 624 24 (by native_decide)

private theorem part027 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 648 672 :=
  Ranges.ofCheck 648 24 (by native_decide)

private theorem part028 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 672 696 :=
  Ranges.ofCheck 672 24 (by native_decide)

private theorem part029 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 696 720 :=
  Ranges.ofCheck 696 24 (by native_decide)

private theorem part030 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 720 744 :=
  Ranges.ofCheck 720 24 (by native_decide)

private theorem part031 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 744 768 :=
  Ranges.ofCheck 744 24 (by native_decide)

private theorem part032 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 768 792 :=
  Ranges.ofCheck 768 24 (by native_decide)

private theorem part033 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 792 816 :=
  Ranges.ofCheck 792 24 (by native_decide)

private theorem part034 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 816 840 :=
  Ranges.ofCheck 816 24 (by native_decide)

private theorem part035 : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 840 864 :=
  Ranges.ofCheck 840 24 (by native_decide)

theorem valid : Ranges.Valid (DiskCovering.N27.PhaseClosure.B17ProductFinite.coreAt DiskCovering.N27.PhaseClosure.B17ProductFinite.coresEight) 432 864 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append part018 part019) (Ranges.append part020 part021)) (Ranges.append (Ranges.append part022 part023) (Ranges.append part024 (Ranges.append part025 part026)))) (Ranges.append (Ranges.append (Ranges.append part027 part028) (Ranges.append part029 part030)) (Ranges.append (Ranges.append part031 part032) (Ranges.append part033 (Ranges.append part034 part035)))))

end DiskCovering.N27.Posterior.Product.CoreEight.Group001
