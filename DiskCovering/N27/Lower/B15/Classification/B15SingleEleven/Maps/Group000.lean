module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Data
meta import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Data
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B15SingleEleven.Maps.Group000

private theorem part000 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 0 24 :=
  Ranges.ofCheck 0 24 (by native_decide)

private theorem part001 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 24 48 :=
  Ranges.ofCheck 24 24 (by native_decide)

private theorem part002 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 48 72 :=
  Ranges.ofCheck 48 24 (by native_decide)

private theorem part003 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 72 96 :=
  Ranges.ofCheck 72 24 (by native_decide)

private theorem part004 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 96 120 :=
  Ranges.ofCheck 96 24 (by native_decide)

private theorem part005 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 120 144 :=
  Ranges.ofCheck 120 24 (by native_decide)

private theorem part006 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 144 168 :=
  Ranges.ofCheck 144 24 (by native_decide)

private theorem part007 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 168 192 :=
  Ranges.ofCheck 168 24 (by native_decide)

private theorem part008 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 192 216 :=
  Ranges.ofCheck 192 24 (by native_decide)

private theorem part009 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 216 240 :=
  Ranges.ofCheck 216 24 (by native_decide)

private theorem part010 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 240 264 :=
  Ranges.ofCheck 240 24 (by native_decide)

private theorem part011 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 264 288 :=
  Ranges.ofCheck 264 24 (by native_decide)

private theorem part012 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 288 312 :=
  Ranges.ofCheck 288 24 (by native_decide)

private theorem part013 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 312 336 :=
  Ranges.ofCheck 312 24 (by native_decide)

private theorem part014 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 336 360 :=
  Ranges.ofCheck 336 24 (by native_decide)

private theorem part015 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 360 384 :=
  Ranges.ofCheck 360 24 (by native_decide)

private theorem part016 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 384 408 :=
  Ranges.ofCheck 384 24 (by native_decide)

private theorem part017 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 408 432 :=
  Ranges.ofCheck 408 24 (by native_decide)

private theorem part018 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 432 456 :=
  Ranges.ofCheck 432 24 (by native_decide)

private theorem part019 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 456 480 :=
  Ranges.ofCheck 456 24 (by native_decide)

private theorem part020 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 480 504 :=
  Ranges.ofCheck 480 24 (by native_decide)

private theorem part021 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 504 528 :=
  Ranges.ofCheck 504 24 (by native_decide)

private theorem part022 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 528 552 :=
  Ranges.ofCheck 528 24 (by native_decide)

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 0 552 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append part000 part001) (Ranges.append part002 (Ranges.append part003 part004))) (Ranges.append (Ranges.append part005 (Ranges.append part006 part007)) (Ranges.append part008 (Ranges.append part009 part010)))) (Ranges.append (Ranges.append (Ranges.append part011 (Ranges.append part012 part013)) (Ranges.append part014 (Ranges.append part015 part016))) (Ranges.append (Ranges.append part017 (Ranges.append part018 part019)) (Ranges.append part020 (Ranges.append part021 part022)))))

end DiskCovering.N27.Classification.B15SingleEleven.Maps.Group000
