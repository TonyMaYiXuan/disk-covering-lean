module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16First.IndexCheck
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16First.IndexCheck
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstLookup.Group000

private theorem part000 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 0 23 :=
  Ranges.ofCheck 0 23 (by native_decide)

private theorem part001 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 23 47 :=
  Ranges.ofCheck 23 24 (by native_decide)

private theorem part002 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 47 70 :=
  Ranges.ofCheck 47 23 (by native_decide)

private theorem part003 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 70 94 :=
  Ranges.ofCheck 70 24 (by native_decide)

private theorem part004 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 94 117 :=
  Ranges.ofCheck 94 23 (by native_decide)

private theorem part005 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 117 141 :=
  Ranges.ofCheck 117 24 (by native_decide)

private theorem part006 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 141 165 :=
  Ranges.ofCheck 141 24 (by native_decide)

private theorem part007 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 165 188 :=
  Ranges.ofCheck 165 23 (by native_decide)

private theorem part008 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 188 212 :=
  Ranges.ofCheck 188 24 (by native_decide)

private theorem part009 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 212 235 :=
  Ranges.ofCheck 212 23 (by native_decide)

private theorem part010 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 235 259 :=
  Ranges.ofCheck 235 24 (by native_decide)

private theorem part011 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 259 282 :=
  Ranges.ofCheck 259 23 (by native_decide)

private theorem part012 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 282 306 :=
  Ranges.ofCheck 282 24 (by native_decide)

private theorem part013 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 306 330 :=
  Ranges.ofCheck 306 24 (by native_decide)

private theorem part014 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 330 353 :=
  Ranges.ofCheck 330 23 (by native_decide)

private theorem part015 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 353 377 :=
  Ranges.ofCheck 353 24 (by native_decide)

private theorem part016 : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 377 400 :=
  Ranges.ofCheck 377 23 (by native_decide)

theorem valid : Ranges.Valid DiskCovering.N27.Posterior.Product.B16First.lookup 0 400 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append part000 part001) (Ranges.append part002 part003)) (Ranges.append (Ranges.append part004 part005) (Ranges.append part006 part007))) (Ranges.append (Ranges.append (Ranges.append part008 part009) (Ranges.append part010 part011)) (Ranges.append (Ranges.append part012 part013) (Ranges.append part014 (Ranges.append part015 part016)))))

end DiskCovering.N27.Posterior.Product.B16FirstLookup.Group000
