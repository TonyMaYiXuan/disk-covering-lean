module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.FormatData
meta import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.FormatData
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B15SingleEleven.Formats.Group010

private theorem part240 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 5756 5780 :=
  Ranges.ofCheck 5756 24 (by native_decide)

private theorem part241 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 5780 5804 :=
  Ranges.ofCheck 5780 24 (by native_decide)

private theorem part242 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 5804 5828 :=
  Ranges.ofCheck 5804 24 (by native_decide)

private theorem part243 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 5828 5852 :=
  Ranges.ofCheck 5828 24 (by native_decide)

private theorem part244 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 5852 5876 :=
  Ranges.ofCheck 5852 24 (by native_decide)

private theorem part245 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 5876 5900 :=
  Ranges.ofCheck 5876 24 (by native_decide)

private theorem part246 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 5900 5924 :=
  Ranges.ofCheck 5900 24 (by native_decide)

private theorem part247 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 5924 5948 :=
  Ranges.ofCheck 5924 24 (by native_decide)

private theorem part248 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 5948 5972 :=
  Ranges.ofCheck 5948 24 (by native_decide)

private theorem part249 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 5972 5996 :=
  Ranges.ofCheck 5972 24 (by native_decide)

private theorem part250 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 5996 6020 :=
  Ranges.ofCheck 5996 24 (by native_decide)

private theorem part251 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 6020 6044 :=
  Ranges.ofCheck 6020 24 (by native_decide)

private theorem part252 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 6044 6067 :=
  Ranges.ofCheck 6044 23 (by native_decide)

private theorem part253 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 6067 6091 :=
  Ranges.ofCheck 6067 24 (by native_decide)

private theorem part254 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 6091 6115 :=
  Ranges.ofCheck 6091 24 (by native_decide)

private theorem part255 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 6115 6139 :=
  Ranges.ofCheck 6115 24 (by native_decide)

private theorem part256 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 6139 6163 :=
  Ranges.ofCheck 6139 24 (by native_decide)

private theorem part257 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 6163 6187 :=
  Ranges.ofCheck 6163 24 (by native_decide)

private theorem part258 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 6187 6211 :=
  Ranges.ofCheck 6187 24 (by native_decide)

private theorem part259 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 6211 6235 :=
  Ranges.ofCheck 6211 24 (by native_decide)

private theorem part260 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 6235 6259 :=
  Ranges.ofCheck 6235 24 (by native_decide)

private theorem part261 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 6259 6283 :=
  Ranges.ofCheck 6259 24 (by native_decide)

private theorem part262 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 6283 6307 :=
  Ranges.ofCheck 6283 24 (by native_decide)

private theorem part263 : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 6307 6331 :=
  Ranges.ofCheck 6307 24 (by native_decide)

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 5756 6331 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append part240 (Ranges.append part241 part242)) (Ranges.append part243 (Ranges.append part244 part245))) (Ranges.append (Ranges.append part246 (Ranges.append part247 part248)) (Ranges.append part249 (Ranges.append part250 part251)))) (Ranges.append (Ranges.append (Ranges.append part252 (Ranges.append part253 part254)) (Ranges.append part255 (Ranges.append part256 part257))) (Ranges.append (Ranges.append part258 (Ranges.append part259 part260)) (Ranges.append part261 (Ranges.append part262 part263)))))

end DiskCovering.N27.Classification.B15SingleEleven.Formats.Group010
