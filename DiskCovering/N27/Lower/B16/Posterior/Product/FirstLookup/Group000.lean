module

public import DiskCovering.N27.Lower.B16.Posterior.Product.First.Part01
meta import DiskCovering.N27.Lower.B16.Posterior.Product.First.Part01
public import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges

@[expose] public section

namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLookup.B16FirstLookup.Group000

private theorem part000 : Residual.Posterior.Product.Ranges.Valid First.B16First.lookup 0 23 :=
  Residual.Posterior.Product.Ranges.ofCheck 0 23 (by native_decide)

private theorem part001 : Residual.Posterior.Product.Ranges.Valid First.B16First.lookup 23 47 :=
  Residual.Posterior.Product.Ranges.ofCheck 23 24 (by native_decide)

private theorem part002 : Residual.Posterior.Product.Ranges.Valid First.B16First.lookup 47 70 :=
  Residual.Posterior.Product.Ranges.ofCheck 47 23 (by native_decide)

private theorem part003 : Residual.Posterior.Product.Ranges.Valid First.B16First.lookup 70 94 :=
  Residual.Posterior.Product.Ranges.ofCheck 70 24 (by native_decide)

private theorem part004 : Residual.Posterior.Product.Ranges.Valid First.B16First.lookup 94 117 :=
  Residual.Posterior.Product.Ranges.ofCheck 94 23 (by native_decide)

private theorem part005 : Residual.Posterior.Product.Ranges.Valid First.B16First.lookup 117 141 :=
  Residual.Posterior.Product.Ranges.ofCheck 117 24 (by native_decide)

private theorem part006 : Residual.Posterior.Product.Ranges.Valid First.B16First.lookup 141 165 :=
  Residual.Posterior.Product.Ranges.ofCheck 141 24 (by native_decide)

private theorem part007 : Residual.Posterior.Product.Ranges.Valid First.B16First.lookup 165 188 :=
  Residual.Posterior.Product.Ranges.ofCheck 165 23 (by native_decide)

private theorem part008 : Residual.Posterior.Product.Ranges.Valid First.B16First.lookup 188 212 :=
  Residual.Posterior.Product.Ranges.ofCheck 188 24 (by native_decide)

private theorem part009 : Residual.Posterior.Product.Ranges.Valid First.B16First.lookup 212 235 :=
  Residual.Posterior.Product.Ranges.ofCheck 212 23 (by native_decide)

private theorem part010 : Residual.Posterior.Product.Ranges.Valid First.B16First.lookup 235 259 :=
  Residual.Posterior.Product.Ranges.ofCheck 235 24 (by native_decide)

private theorem part011 : Residual.Posterior.Product.Ranges.Valid First.B16First.lookup 259 282 :=
  Residual.Posterior.Product.Ranges.ofCheck 259 23 (by native_decide)

private theorem part012 : Residual.Posterior.Product.Ranges.Valid First.B16First.lookup 282 306 :=
  Residual.Posterior.Product.Ranges.ofCheck 282 24 (by native_decide)

private theorem part013 : Residual.Posterior.Product.Ranges.Valid First.B16First.lookup 306 330 :=
  Residual.Posterior.Product.Ranges.ofCheck 306 24 (by native_decide)

private theorem part014 : Residual.Posterior.Product.Ranges.Valid First.B16First.lookup 330 353 :=
  Residual.Posterior.Product.Ranges.ofCheck 330 23 (by native_decide)

private theorem part015 : Residual.Posterior.Product.Ranges.Valid First.B16First.lookup 353 377 :=
  Residual.Posterior.Product.Ranges.ofCheck 353 24 (by native_decide)

private theorem part016 : Residual.Posterior.Product.Ranges.Valid First.B16First.lookup 377 400 :=
  Residual.Posterior.Product.Ranges.ofCheck 377 23 (by native_decide)

theorem valid : Residual.Posterior.Product.Ranges.Valid First.B16First.lookup 0 400 :=
  (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append part000 part001) (Residual.Posterior.Product.Ranges.append part002 part003)) (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append part004 part005) (Residual.Posterior.Product.Ranges.append part006 part007))) (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append part008 part009) (Residual.Posterior.Product.Ranges.append part010 part011)) (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append part012 part013) (Residual.Posterior.Product.Ranges.append part014 (Residual.Posterior.Product.Ranges.append part015 part016)))))

end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLookup.B16FirstLookup.Group000
