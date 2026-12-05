module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.FormatData
meta import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.FormatData
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B15SingleEleven.Formats.Group000

private theorem part000 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 0 23 :=
  Ranges.ofCheck 0 23 (by native_decide)

private theorem part001 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 23 47 :=
  Ranges.ofCheck 23 24 (by native_decide)

private theorem part002 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 47 71 :=
  Ranges.ofCheck 47 24 (by native_decide)

private theorem part003 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 71 95 :=
  Ranges.ofCheck 71 24 (by native_decide)

private theorem part004 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 95 119 :=
  Ranges.ofCheck 95 24 (by native_decide)

private theorem part005 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 119 143 :=
  Ranges.ofCheck 119 24 (by native_decide)

private theorem part006 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 143 167 :=
  Ranges.ofCheck 143 24 (by native_decide)

private theorem part007 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 167 191 :=
  Ranges.ofCheck 167 24 (by native_decide)

private theorem part008 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 191 215 :=
  Ranges.ofCheck 191 24 (by native_decide)

private theorem part009 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 215 239 :=
  Ranges.ofCheck 215 24 (by native_decide)

private theorem part010 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 239 263 :=
  Ranges.ofCheck 239 24 (by native_decide)

private theorem part011 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 263 287 :=
  Ranges.ofCheck 263 24 (by native_decide)

private theorem part012 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 287 311 :=
  Ranges.ofCheck 287 24 (by native_decide)

private theorem part013 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 311 335 :=
  Ranges.ofCheck 311 24 (by native_decide)

private theorem part014 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 335 359 :=
  Ranges.ofCheck 335 24 (by native_decide)

private theorem part015 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 359 383 :=
  Ranges.ofCheck 359 24 (by native_decide)

private theorem part016 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 383 407 :=
  Ranges.ofCheck 383 24 (by native_decide)

private theorem part017 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 407 431 :=
  Ranges.ofCheck 407 24 (by native_decide)

private theorem part018 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 431 455 :=
  Ranges.ofCheck 431 24 (by native_decide)

private theorem part019 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 455 479 :=
  Ranges.ofCheck 455 24 (by native_decide)

private theorem part020 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 479 503 :=
  Ranges.ofCheck 479 24 (by native_decide)

private theorem part021 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 503 527 :=
  Ranges.ofCheck 503 24 (by native_decide)

private theorem part022 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 527 551 :=
  Ranges.ofCheck 527 24 (by native_decide)

private theorem part023 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 551 575 :=
  Ranges.ofCheck 551 24 (by native_decide)

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 0 575 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append part000 (Ranges.append part001 part002)) (Ranges.append part003 (Ranges.append part004 part005))) (Ranges.append (Ranges.append part006 (Ranges.append part007 part008)) (Ranges.append part009 (Ranges.append part010 part011)))) (Ranges.append (Ranges.append (Ranges.append part012 (Ranges.append part013 part014)) (Ranges.append part015 (Ranges.append part016 part017))) (Ranges.append (Ranges.append part018 (Ranges.append part019 part020)) (Ranges.append part021 (Ranges.append part022 part023)))))

end DiskCovering.N27.Classification.B15SingleEleven.Formats.Group000
