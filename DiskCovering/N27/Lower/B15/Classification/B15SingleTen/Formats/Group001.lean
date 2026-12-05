module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.FormatData
meta import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.FormatData
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B15SingleTen.Formats.Group001

private theorem part020 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 478 502 :=
  Ranges.ofCheck 478 24 (by native_decide)

private theorem part021 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 502 526 :=
  Ranges.ofCheck 502 24 (by native_decide)

private theorem part022 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 526 550 :=
  Ranges.ofCheck 526 24 (by native_decide)

private theorem part023 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 550 574 :=
  Ranges.ofCheck 550 24 (by native_decide)

private theorem part024 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 574 598 :=
  Ranges.ofCheck 574 24 (by native_decide)

private theorem part025 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 598 622 :=
  Ranges.ofCheck 598 24 (by native_decide)

private theorem part026 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 622 646 :=
  Ranges.ofCheck 622 24 (by native_decide)

private theorem part027 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 646 669 :=
  Ranges.ofCheck 646 23 (by native_decide)

private theorem part028 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 669 693 :=
  Ranges.ofCheck 669 24 (by native_decide)

private theorem part029 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 693 717 :=
  Ranges.ofCheck 693 24 (by native_decide)

private theorem part030 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 717 741 :=
  Ranges.ofCheck 717 24 (by native_decide)

private theorem part031 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 741 765 :=
  Ranges.ofCheck 741 24 (by native_decide)

private theorem part032 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 765 789 :=
  Ranges.ofCheck 765 24 (by native_decide)

private theorem part033 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 789 813 :=
  Ranges.ofCheck 789 24 (by native_decide)

private theorem part034 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 813 837 :=
  Ranges.ofCheck 813 24 (by native_decide)

private theorem part035 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 837 861 :=
  Ranges.ofCheck 837 24 (by native_decide)

private theorem part036 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 861 885 :=
  Ranges.ofCheck 861 24 (by native_decide)

private theorem part037 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 885 909 :=
  Ranges.ofCheck 885 24 (by native_decide)

private theorem part038 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 909 933 :=
  Ranges.ofCheck 909 24 (by native_decide)

private theorem part039 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 933 957 :=
  Ranges.ofCheck 933 24 (by native_decide)

private theorem part040 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 957 981 :=
  Ranges.ofCheck 957 24 (by native_decide)

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 478 981 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append part020 part021) (Ranges.append part022 (Ranges.append part023 part024))) (Ranges.append (Ranges.append part025 part026) (Ranges.append part027 (Ranges.append part028 part029)))) (Ranges.append (Ranges.append (Ranges.append part030 part031) (Ranges.append part032 (Ranges.append part033 part034))) (Ranges.append (Ranges.append part035 (Ranges.append part036 part037)) (Ranges.append part038 (Ranges.append part039 part040)))))

end DiskCovering.N27.Classification.B15SingleTen.Formats.Group001
