module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Data
meta import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Data
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B15SingleTen.Columns.Group000

private theorem part000 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 0 23 :=
  Ranges.ofCheck 0 23 (by native_decide)

private theorem part001 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 23 47 :=
  Ranges.ofCheck 23 24 (by native_decide)

private theorem part002 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 47 71 :=
  Ranges.ofCheck 47 24 (by native_decide)

private theorem part003 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 71 95 :=
  Ranges.ofCheck 71 24 (by native_decide)

private theorem part004 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 95 119 :=
  Ranges.ofCheck 95 24 (by native_decide)

private theorem part005 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 119 143 :=
  Ranges.ofCheck 119 24 (by native_decide)

private theorem part006 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 143 167 :=
  Ranges.ofCheck 143 24 (by native_decide)

private theorem part007 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 167 191 :=
  Ranges.ofCheck 167 24 (by native_decide)

private theorem part008 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 191 215 :=
  Ranges.ofCheck 191 24 (by native_decide)

private theorem part009 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 215 239 :=
  Ranges.ofCheck 215 24 (by native_decide)

private theorem part010 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 239 263 :=
  Ranges.ofCheck 239 24 (by native_decide)

private theorem part011 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 263 287 :=
  Ranges.ofCheck 263 24 (by native_decide)

private theorem part012 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 287 311 :=
  Ranges.ofCheck 287 24 (by native_decide)

private theorem part013 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 311 335 :=
  Ranges.ofCheck 311 24 (by native_decide)

private theorem part014 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 335 359 :=
  Ranges.ofCheck 335 24 (by native_decide)

private theorem part015 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 359 383 :=
  Ranges.ofCheck 359 24 (by native_decide)

private theorem part016 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 383 407 :=
  Ranges.ofCheck 383 24 (by native_decide)

private theorem part017 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 407 431 :=
  Ranges.ofCheck 407 24 (by native_decide)

private theorem part018 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 431 455 :=
  Ranges.ofCheck 431 24 (by native_decide)

private theorem part019 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 455 479 :=
  Ranges.ofCheck 455 24 (by native_decide)

private theorem part020 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 479 503 :=
  Ranges.ofCheck 479 24 (by native_decide)

private theorem part021 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 503 527 :=
  Ranges.ofCheck 503 24 (by native_decide)

private theorem part022 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 527 551 :=
  Ranges.ofCheck 527 24 (by native_decide)

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 0 551 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append part000 part001) (Ranges.append part002 (Ranges.append part003 part004))) (Ranges.append (Ranges.append part005 (Ranges.append part006 part007)) (Ranges.append part008 (Ranges.append part009 part010)))) (Ranges.append (Ranges.append (Ranges.append part011 (Ranges.append part012 part013)) (Ranges.append part014 (Ranges.append part015 part016))) (Ranges.append (Ranges.append part017 (Ranges.append part018 part019)) (Ranges.append part020 (Ranges.append part021 part022)))))

end DiskCovering.N27.Classification.B15SingleTen.Columns.Group000
