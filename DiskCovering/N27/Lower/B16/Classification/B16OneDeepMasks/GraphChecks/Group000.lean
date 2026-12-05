module

public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.Data
meta import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.Data
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B16OneDeepMasks.GraphChecks.Group000

private theorem part000 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.check 0 23 :=
  Ranges.ofCheck 0 23 (by native_decide)

private theorem part001 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.check 23 47 :=
  Ranges.ofCheck 23 24 (by native_decide)

private theorem part002 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.check 47 71 :=
  Ranges.ofCheck 47 24 (by native_decide)

private theorem part003 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.check 71 95 :=
  Ranges.ofCheck 71 24 (by native_decide)

private theorem part004 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.check 95 119 :=
  Ranges.ofCheck 95 24 (by native_decide)

private theorem part005 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.check 119 143 :=
  Ranges.ofCheck 119 24 (by native_decide)

private theorem part006 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.check 143 166 :=
  Ranges.ofCheck 143 23 (by native_decide)

private theorem part007 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.check 166 190 :=
  Ranges.ofCheck 166 24 (by native_decide)

private theorem part008 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.check 190 214 :=
  Ranges.ofCheck 190 24 (by native_decide)

private theorem part009 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.check 214 238 :=
  Ranges.ofCheck 214 24 (by native_decide)

private theorem part010 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.check 238 262 :=
  Ranges.ofCheck 238 24 (by native_decide)

private theorem part011 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.check 262 286 :=
  Ranges.ofCheck 262 24 (by native_decide)

private theorem part012 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.check 286 309 :=
  Ranges.ofCheck 286 23 (by native_decide)

private theorem part013 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.check 309 333 :=
  Ranges.ofCheck 309 24 (by native_decide)

private theorem part014 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.check 333 357 :=
  Ranges.ofCheck 333 24 (by native_decide)

private theorem part015 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.check 357 381 :=
  Ranges.ofCheck 357 24 (by native_decide)

private theorem part016 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.check 381 405 :=
  Ranges.ofCheck 381 24 (by native_decide)

private theorem part017 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.check 405 429 :=
  Ranges.ofCheck 405 24 (by native_decide)

private theorem part018 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.check 429 452 :=
  Ranges.ofCheck 429 23 (by native_decide)

private theorem part019 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.check 452 476 :=
  Ranges.ofCheck 452 24 (by native_decide)

private theorem part020 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.check 476 500 :=
  Ranges.ofCheck 476 24 (by native_decide)

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.check 0 500 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append part000 part001) (Ranges.append part002 (Ranges.append part003 part004))) (Ranges.append (Ranges.append part005 part006) (Ranges.append part007 (Ranges.append part008 part009)))) (Ranges.append (Ranges.append (Ranges.append part010 part011) (Ranges.append part012 (Ranges.append part013 part014))) (Ranges.append (Ranges.append part015 (Ranges.append part016 part017)) (Ranges.append part018 (Ranges.append part019 part020)))))

end DiskCovering.N27.Classification.B16OneDeepMasks.GraphChecks.Group000
