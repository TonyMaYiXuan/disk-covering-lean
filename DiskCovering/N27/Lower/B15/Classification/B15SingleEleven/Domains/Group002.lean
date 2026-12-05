module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Data
meta import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Data
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B15SingleEleven.Domains.Group002

private theorem part043 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1024 1047 :=
  Ranges.ofCheck 1024 23 (by native_decide)

private theorem part044 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1047 1071 :=
  Ranges.ofCheck 1047 24 (by native_decide)

private theorem part045 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1071 1095 :=
  Ranges.ofCheck 1071 24 (by native_decide)

private theorem part046 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1095 1119 :=
  Ranges.ofCheck 1095 24 (by native_decide)

private theorem part047 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1119 1143 :=
  Ranges.ofCheck 1119 24 (by native_decide)

private theorem part048 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1143 1166 :=
  Ranges.ofCheck 1143 23 (by native_decide)

private theorem part049 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1166 1190 :=
  Ranges.ofCheck 1166 24 (by native_decide)

private theorem part050 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1190 1214 :=
  Ranges.ofCheck 1190 24 (by native_decide)

private theorem part051 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1214 1238 :=
  Ranges.ofCheck 1214 24 (by native_decide)

private theorem part052 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1238 1262 :=
  Ranges.ofCheck 1238 24 (by native_decide)

private theorem part053 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1262 1285 :=
  Ranges.ofCheck 1262 23 (by native_decide)

private theorem part054 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1285 1309 :=
  Ranges.ofCheck 1285 24 (by native_decide)

private theorem part055 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1309 1333 :=
  Ranges.ofCheck 1309 24 (by native_decide)

private theorem part056 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1333 1357 :=
  Ranges.ofCheck 1333 24 (by native_decide)

private theorem part057 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1357 1381 :=
  Ranges.ofCheck 1357 24 (by native_decide)

private theorem part058 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1381 1405 :=
  Ranges.ofCheck 1381 24 (by native_decide)

private theorem part059 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1405 1428 :=
  Ranges.ofCheck 1405 23 (by native_decide)

private theorem part060 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1428 1452 :=
  Ranges.ofCheck 1428 24 (by native_decide)

private theorem part061 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1452 1476 :=
  Ranges.ofCheck 1452 24 (by native_decide)

private theorem part062 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1476 1500 :=
  Ranges.ofCheck 1476 24 (by native_decide)

private theorem part063 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1500 1524 :=
  Ranges.ofCheck 1500 24 (by native_decide)

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 1024 1524 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append part043 part044) (Ranges.append part045 (Ranges.append part046 part047))) (Ranges.append (Ranges.append part048 part049) (Ranges.append part050 (Ranges.append part051 part052)))) (Ranges.append (Ranges.append (Ranges.append part053 part054) (Ranges.append part055 (Ranges.append part056 part057))) (Ranges.append (Ranges.append part058 (Ranges.append part059 part060)) (Ranges.append part061 (Ranges.append part062 part063)))))

end DiskCovering.N27.Classification.B15SingleEleven.Domains.Group002
