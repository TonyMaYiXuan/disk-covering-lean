module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.FormatData
meta import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.FormatData
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B15SingleTen.Formats.Group000

private theorem part000 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 0 23 :=
  Ranges.ofCheck 0 23 (by native_decide)

private theorem part001 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 23 47 :=
  Ranges.ofCheck 23 24 (by native_decide)

private theorem part002 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 47 71 :=
  Ranges.ofCheck 47 24 (by native_decide)

private theorem part003 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 71 95 :=
  Ranges.ofCheck 71 24 (by native_decide)

private theorem part004 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 95 119 :=
  Ranges.ofCheck 95 24 (by native_decide)

private theorem part005 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 119 143 :=
  Ranges.ofCheck 119 24 (by native_decide)

private theorem part006 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 143 167 :=
  Ranges.ofCheck 143 24 (by native_decide)

private theorem part007 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 167 191 :=
  Ranges.ofCheck 167 24 (by native_decide)

private theorem part008 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 191 215 :=
  Ranges.ofCheck 191 24 (by native_decide)

private theorem part009 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 215 239 :=
  Ranges.ofCheck 215 24 (by native_decide)

private theorem part010 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 239 263 :=
  Ranges.ofCheck 239 24 (by native_decide)

private theorem part011 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 263 287 :=
  Ranges.ofCheck 263 24 (by native_decide)

private theorem part012 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 287 311 :=
  Ranges.ofCheck 287 24 (by native_decide)

private theorem part013 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 311 334 :=
  Ranges.ofCheck 311 23 (by native_decide)

private theorem part014 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 334 358 :=
  Ranges.ofCheck 334 24 (by native_decide)

private theorem part015 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 358 382 :=
  Ranges.ofCheck 358 24 (by native_decide)

private theorem part016 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 382 406 :=
  Ranges.ofCheck 382 24 (by native_decide)

private theorem part017 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 406 430 :=
  Ranges.ofCheck 406 24 (by native_decide)

private theorem part018 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 430 454 :=
  Ranges.ofCheck 430 24 (by native_decide)

private theorem part019 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 454 478 :=
  Ranges.ofCheck 454 24 (by native_decide)

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 0 478 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append part000 part001) (Ranges.append part002 (Ranges.append part003 part004))) (Ranges.append (Ranges.append part005 part006) (Ranges.append part007 (Ranges.append part008 part009)))) (Ranges.append (Ranges.append (Ranges.append part010 part011) (Ranges.append part012 (Ranges.append part013 part014))) (Ranges.append (Ranges.append part015 part016) (Ranges.append part017 (Ranges.append part018 part019)))))

end DiskCovering.N27.Classification.B15SingleTen.Formats.Group000
