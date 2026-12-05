module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.FormatData
meta import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.FormatData
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B15SingleEleven.Formats.Group015

private theorem part360 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 8634 8658 :=
  Ranges.ofCheck 8634 24 (by native_decide)

private theorem part361 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 8658 8682 :=
  Ranges.ofCheck 8658 24 (by native_decide)

private theorem part362 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 8682 8706 :=
  Ranges.ofCheck 8682 24 (by native_decide)

private theorem part363 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 8706 8730 :=
  Ranges.ofCheck 8706 24 (by native_decide)

private theorem part364 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 8730 8754 :=
  Ranges.ofCheck 8730 24 (by native_decide)

private theorem part365 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 8754 8778 :=
  Ranges.ofCheck 8754 24 (by native_decide)

private theorem part366 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 8778 8802 :=
  Ranges.ofCheck 8778 24 (by native_decide)

private theorem part367 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 8802 8826 :=
  Ranges.ofCheck 8802 24 (by native_decide)

private theorem part368 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 8826 8850 :=
  Ranges.ofCheck 8826 24 (by native_decide)

private theorem part369 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 8850 8874 :=
  Ranges.ofCheck 8850 24 (by native_decide)

private theorem part370 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 8874 8898 :=
  Ranges.ofCheck 8874 24 (by native_decide)

private theorem part371 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 8898 8922 :=
  Ranges.ofCheck 8898 24 (by native_decide)

private theorem part372 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 8922 8946 :=
  Ranges.ofCheck 8922 24 (by native_decide)

private theorem part373 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 8946 8970 :=
  Ranges.ofCheck 8946 24 (by native_decide)

private theorem part374 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 8970 8994 :=
  Ranges.ofCheck 8970 24 (by native_decide)

private theorem part375 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 8994 9018 :=
  Ranges.ofCheck 8994 24 (by native_decide)

private theorem part376 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 9018 9042 :=
  Ranges.ofCheck 9018 24 (by native_decide)

private theorem part377 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 9042 9066 :=
  Ranges.ofCheck 9042 24 (by native_decide)

private theorem part378 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 9066 9089 :=
  Ranges.ofCheck 9066 23 (by native_decide)

private theorem part379 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 9089 9113 :=
  Ranges.ofCheck 9089 24 (by native_decide)

private theorem part380 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 9113 9137 :=
  Ranges.ofCheck 9113 24 (by native_decide)

private theorem part381 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 9137 9161 :=
  Ranges.ofCheck 9137 24 (by native_decide)

private theorem part382 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 9161 9185 :=
  Ranges.ofCheck 9161 24 (by native_decide)

private theorem part383 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 9185 9209 :=
  Ranges.ofCheck 9185 24 (by native_decide)

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 8634 9209 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append part360 (Ranges.append part361 part362)) (Ranges.append part363 (Ranges.append part364 part365))) (Ranges.append (Ranges.append part366 (Ranges.append part367 part368)) (Ranges.append part369 (Ranges.append part370 part371)))) (Ranges.append (Ranges.append (Ranges.append part372 (Ranges.append part373 part374)) (Ranges.append part375 (Ranges.append part376 part377))) (Ranges.append (Ranges.append part378 (Ranges.append part379 part380)) (Ranges.append part381 (Ranges.append part382 part383)))))

end DiskCovering.N27.Classification.B15SingleEleven.Formats.Group015
