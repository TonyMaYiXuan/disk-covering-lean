module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Data
meta import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Data
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B15SingleEleven.Domains.Group003

private theorem part064 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1524 1547 :=
  Ranges.ofCheck 1524 23 (by native_decide)

private theorem part065 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1547 1571 :=
  Ranges.ofCheck 1547 24 (by native_decide)

private theorem part066 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1571 1595 :=
  Ranges.ofCheck 1571 24 (by native_decide)

private theorem part067 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1595 1619 :=
  Ranges.ofCheck 1595 24 (by native_decide)

private theorem part068 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1619 1643 :=
  Ranges.ofCheck 1619 24 (by native_decide)

private theorem part069 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1643 1666 :=
  Ranges.ofCheck 1643 23 (by native_decide)

private theorem part070 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1666 1690 :=
  Ranges.ofCheck 1666 24 (by native_decide)

private theorem part071 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1690 1714 :=
  Ranges.ofCheck 1690 24 (by native_decide)

private theorem part072 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1714 1738 :=
  Ranges.ofCheck 1714 24 (by native_decide)

private theorem part073 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1738 1762 :=
  Ranges.ofCheck 1738 24 (by native_decide)

private theorem part074 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1762 1786 :=
  Ranges.ofCheck 1762 24 (by native_decide)

private theorem part075 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1786 1809 :=
  Ranges.ofCheck 1786 23 (by native_decide)

private theorem part076 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1809 1833 :=
  Ranges.ofCheck 1809 24 (by native_decide)

private theorem part077 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1833 1857 :=
  Ranges.ofCheck 1833 24 (by native_decide)

private theorem part078 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1857 1881 :=
  Ranges.ofCheck 1857 24 (by native_decide)

private theorem part079 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1881 1905 :=
  Ranges.ofCheck 1881 24 (by native_decide)

private theorem part080 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1905 1928 :=
  Ranges.ofCheck 1905 23 (by native_decide)

private theorem part081 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1928 1952 :=
  Ranges.ofCheck 1928 24 (by native_decide)

private theorem part082 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1952 1976 :=
  Ranges.ofCheck 1952 24 (by native_decide)

private theorem part083 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1976 2000 :=
  Ranges.ofCheck 1976 24 (by native_decide)

private theorem part084 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 2000 2024 :=
  Ranges.ofCheck 2000 24 (by native_decide)

private theorem part085 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 2024 2048 :=
  Ranges.ofCheck 2024 24 (by native_decide)

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1524 2048 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append part064 part065) (Ranges.append part066 (Ranges.append part067 part068))) (Ranges.append (Ranges.append part069 (Ranges.append part070 part071)) (Ranges.append part072 (Ranges.append part073 part074)))) (Ranges.append (Ranges.append (Ranges.append part075 part076) (Ranges.append part077 (Ranges.append part078 part079))) (Ranges.append (Ranges.append part080 (Ranges.append part081 part082)) (Ranges.append part083 (Ranges.append part084 part085)))))

end DiskCovering.N27.Classification.B15SingleEleven.Domains.Group003
