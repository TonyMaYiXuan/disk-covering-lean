module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Data
meta import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Data
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B15SingleEleven.Domains.Group000

private theorem part000 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 0 23 :=
  Ranges.ofCheck 0 23 (by native_decide)

private theorem part001 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 23 47 :=
  Ranges.ofCheck 23 24 (by native_decide)

private theorem part002 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 47 71 :=
  Ranges.ofCheck 47 24 (by native_decide)

private theorem part003 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 71 95 :=
  Ranges.ofCheck 71 24 (by native_decide)

private theorem part004 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 95 119 :=
  Ranges.ofCheck 95 24 (by native_decide)

private theorem part005 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 119 142 :=
  Ranges.ofCheck 119 23 (by native_decide)

private theorem part006 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 142 166 :=
  Ranges.ofCheck 142 24 (by native_decide)

private theorem part007 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 166 190 :=
  Ranges.ofCheck 166 24 (by native_decide)

private theorem part008 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 190 214 :=
  Ranges.ofCheck 190 24 (by native_decide)

private theorem part009 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 214 238 :=
  Ranges.ofCheck 214 24 (by native_decide)

private theorem part010 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 238 261 :=
  Ranges.ofCheck 238 23 (by native_decide)

private theorem part011 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 261 285 :=
  Ranges.ofCheck 261 24 (by native_decide)

private theorem part012 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 285 309 :=
  Ranges.ofCheck 285 24 (by native_decide)

private theorem part013 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 309 333 :=
  Ranges.ofCheck 309 24 (by native_decide)

private theorem part014 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 333 357 :=
  Ranges.ofCheck 333 24 (by native_decide)

private theorem part015 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 357 381 :=
  Ranges.ofCheck 357 24 (by native_decide)

private theorem part016 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 381 404 :=
  Ranges.ofCheck 381 23 (by native_decide)

private theorem part017 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 404 428 :=
  Ranges.ofCheck 404 24 (by native_decide)

private theorem part018 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 428 452 :=
  Ranges.ofCheck 428 24 (by native_decide)

private theorem part019 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 452 476 :=
  Ranges.ofCheck 452 24 (by native_decide)

private theorem part020 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 476 500 :=
  Ranges.ofCheck 476 24 (by native_decide)

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 0 500 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append part000 part001) (Ranges.append part002 (Ranges.append part003 part004))) (Ranges.append (Ranges.append part005 part006) (Ranges.append part007 (Ranges.append part008 part009)))) (Ranges.append (Ranges.append (Ranges.append part010 part011) (Ranges.append part012 (Ranges.append part013 part014))) (Ranges.append (Ranges.append part015 (Ranges.append part016 part017)) (Ranges.append part018 (Ranges.append part019 part020)))))

end DiskCovering.N27.Classification.B15SingleEleven.Domains.Group000
