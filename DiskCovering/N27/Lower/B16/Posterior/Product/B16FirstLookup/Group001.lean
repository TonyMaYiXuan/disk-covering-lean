module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16First.IndexCheck
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16First.IndexCheck
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstLookup.Group001

private theorem part017 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 400 424 :=
  Ranges.ofCheck 400 24 (by native_decide)

private theorem part018 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 424 447 :=
  Ranges.ofCheck 424 23 (by native_decide)

private theorem part019 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 447 471 :=
  Ranges.ofCheck 447 24 (by native_decide)

private theorem part020 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 471 495 :=
  Ranges.ofCheck 471 24 (by native_decide)

private theorem part021 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 495 518 :=
  Ranges.ofCheck 495 23 (by native_decide)

private theorem part022 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 518 542 :=
  Ranges.ofCheck 518 24 (by native_decide)

private theorem part023 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 542 565 :=
  Ranges.ofCheck 542 23 (by native_decide)

private theorem part024 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 565 589 :=
  Ranges.ofCheck 565 24 (by native_decide)

private theorem part025 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 589 612 :=
  Ranges.ofCheck 589 23 (by native_decide)

private theorem part026 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 612 636 :=
  Ranges.ofCheck 612 24 (by native_decide)

private theorem part027 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 636 660 :=
  Ranges.ofCheck 636 24 (by native_decide)

private theorem part028 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 660 683 :=
  Ranges.ofCheck 660 23 (by native_decide)

private theorem part029 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 683 707 :=
  Ranges.ofCheck 683 24 (by native_decide)

private theorem part030 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 707 730 :=
  Ranges.ofCheck 707 23 (by native_decide)

private theorem part031 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 730 754 :=
  Ranges.ofCheck 730 24 (by native_decide)

private theorem part032 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 754 777 :=
  Ranges.ofCheck 754 23 (by native_decide)

private theorem part033 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 777 801 :=
  Ranges.ofCheck 777 24 (by native_decide)

private theorem part034 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 801 825 :=
  Ranges.ofCheck 801 24 (by native_decide)

theorem valid : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 400 825 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append part017 part018) (Ranges.append part019 part020)) (Ranges.append (Ranges.append part021 part022) (Ranges.append part023 (Ranges.append part024 part025)))) (Ranges.append (Ranges.append (Ranges.append part026 part027) (Ranges.append part028 part029)) (Ranges.append (Ranges.append part030 part031) (Ranges.append part032 (Ranges.append part033 part034)))))

end DiskCovering.N27.Posterior.Product.B16FirstLookup.Group001
