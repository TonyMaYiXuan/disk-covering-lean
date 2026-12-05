module

public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMaps
meta import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMaps
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B16OneDeepMasks.MapChecks.Group001

private theorem part023 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 550 574 :=
  Ranges.ofCheck 550 24 (by native_decide)

private theorem part024 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 574 598 :=
  Ranges.ofCheck 574 24 (by native_decide)

private theorem part025 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 598 622 :=
  Ranges.ofCheck 598 24 (by native_decide)

private theorem part026 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 622 645 :=
  Ranges.ofCheck 622 23 (by native_decide)

private theorem part027 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 645 669 :=
  Ranges.ofCheck 645 24 (by native_decide)

private theorem part028 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 669 693 :=
  Ranges.ofCheck 669 24 (by native_decide)

private theorem part029 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 693 717 :=
  Ranges.ofCheck 693 24 (by native_decide)

private theorem part030 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 717 741 :=
  Ranges.ofCheck 717 24 (by native_decide)

private theorem part031 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 741 765 :=
  Ranges.ofCheck 741 24 (by native_decide)

private theorem part032 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 765 789 :=
  Ranges.ofCheck 765 24 (by native_decide)

private theorem part033 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 789 813 :=
  Ranges.ofCheck 789 24 (by native_decide)

private theorem part034 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 813 837 :=
  Ranges.ofCheck 813 24 (by native_decide)

private theorem part035 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 837 861 :=
  Ranges.ofCheck 837 24 (by native_decide)

private theorem part036 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 861 885 :=
  Ranges.ofCheck 861 24 (by native_decide)

private theorem part037 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 885 909 :=
  Ranges.ofCheck 885 24 (by native_decide)

private theorem part038 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 909 933 :=
  Ranges.ofCheck 909 24 (by native_decide)

private theorem part039 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 933 957 :=
  Ranges.ofCheck 933 24 (by native_decide)

private theorem part040 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 957 980 :=
  Ranges.ofCheck 957 23 (by native_decide)

private theorem part041 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 980 1004 :=
  Ranges.ofCheck 980 24 (by native_decide)

private theorem part042 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 1004 1028 :=
  Ranges.ofCheck 1004 24 (by native_decide)

private theorem part043 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 1028 1052 :=
  Ranges.ofCheck 1028 24 (by native_decide)

private theorem part044 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 1052 1076 :=
  Ranges.ofCheck 1052 24 (by native_decide)

private theorem part045 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 1076 1100 :=
  Ranges.ofCheck 1076 24 (by native_decide)

private theorem part046 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 1100 1124 :=
  Ranges.ofCheck 1100 24 (by native_decide)

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 550 1124 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append part023 (Ranges.append part024 part025)) (Ranges.append part026 (Ranges.append part027 part028))) (Ranges.append (Ranges.append part029 (Ranges.append part030 part031)) (Ranges.append part032 (Ranges.append part033 part034)))) (Ranges.append (Ranges.append (Ranges.append part035 (Ranges.append part036 part037)) (Ranges.append part038 (Ranges.append part039 part040))) (Ranges.append (Ranges.append part041 (Ranges.append part042 part043)) (Ranges.append part044 (Ranges.append part045 part046)))))

end DiskCovering.N27.Classification.B16OneDeepMasks.MapChecks.Group001
