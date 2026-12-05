module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Data
meta import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Data
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B15SingleEleven.Domains.Group001

private theorem part021 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 500 523 :=
  Ranges.ofCheck 500 23 (by native_decide)

private theorem part022 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 523 547 :=
  Ranges.ofCheck 523 24 (by native_decide)

private theorem part023 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 547 571 :=
  Ranges.ofCheck 547 24 (by native_decide)

private theorem part024 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 571 595 :=
  Ranges.ofCheck 571 24 (by native_decide)

private theorem part025 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 595 619 :=
  Ranges.ofCheck 595 24 (by native_decide)

private theorem part026 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 619 642 :=
  Ranges.ofCheck 619 23 (by native_decide)

private theorem part027 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 642 666 :=
  Ranges.ofCheck 642 24 (by native_decide)

private theorem part028 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 666 690 :=
  Ranges.ofCheck 666 24 (by native_decide)

private theorem part029 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 690 714 :=
  Ranges.ofCheck 690 24 (by native_decide)

private theorem part030 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 714 738 :=
  Ranges.ofCheck 714 24 (by native_decide)

private theorem part031 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 738 762 :=
  Ranges.ofCheck 738 24 (by native_decide)

private theorem part032 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 762 785 :=
  Ranges.ofCheck 762 23 (by native_decide)

private theorem part033 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 785 809 :=
  Ranges.ofCheck 785 24 (by native_decide)

private theorem part034 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 809 833 :=
  Ranges.ofCheck 809 24 (by native_decide)

private theorem part035 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 833 857 :=
  Ranges.ofCheck 833 24 (by native_decide)

private theorem part036 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 857 881 :=
  Ranges.ofCheck 857 24 (by native_decide)

private theorem part037 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 881 904 :=
  Ranges.ofCheck 881 23 (by native_decide)

private theorem part038 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 904 928 :=
  Ranges.ofCheck 904 24 (by native_decide)

private theorem part039 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 928 952 :=
  Ranges.ofCheck 928 24 (by native_decide)

private theorem part040 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 952 976 :=
  Ranges.ofCheck 952 24 (by native_decide)

private theorem part041 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 976 1000 :=
  Ranges.ofCheck 976 24 (by native_decide)

private theorem part042 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1000 1024 :=
  Ranges.ofCheck 1000 24 (by native_decide)

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 500 1024 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append part021 part022) (Ranges.append part023 (Ranges.append part024 part025))) (Ranges.append (Ranges.append part026 (Ranges.append part027 part028)) (Ranges.append part029 (Ranges.append part030 part031)))) (Ranges.append (Ranges.append (Ranges.append part032 part033) (Ranges.append part034 (Ranges.append part035 part036))) (Ranges.append (Ranges.append part037 (Ranges.append part038 part039)) (Ranges.append part040 (Ranges.append part041 part042)))))

end DiskCovering.N27.Classification.B15SingleEleven.Domains.Group001
