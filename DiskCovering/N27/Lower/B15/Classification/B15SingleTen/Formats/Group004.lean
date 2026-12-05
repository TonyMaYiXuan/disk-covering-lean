module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.FormatData
meta import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.FormatData
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B15SingleTen.Formats.Group004

private theorem part082 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 1962 1985 :=
  Ranges.ofCheck 1962 23 (by native_decide)

private theorem part083 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 1985 2009 :=
  Ranges.ofCheck 1985 24 (by native_decide)

private theorem part084 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 2009 2033 :=
  Ranges.ofCheck 2009 24 (by native_decide)

private theorem part085 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 2033 2057 :=
  Ranges.ofCheck 2033 24 (by native_decide)

private theorem part086 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 2057 2081 :=
  Ranges.ofCheck 2057 24 (by native_decide)

private theorem part087 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 2081 2105 :=
  Ranges.ofCheck 2081 24 (by native_decide)

private theorem part088 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 2105 2129 :=
  Ranges.ofCheck 2105 24 (by native_decide)

private theorem part089 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 2129 2153 :=
  Ranges.ofCheck 2129 24 (by native_decide)

private theorem part090 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 2153 2177 :=
  Ranges.ofCheck 2153 24 (by native_decide)

private theorem part091 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 2177 2201 :=
  Ranges.ofCheck 2177 24 (by native_decide)

private theorem part092 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 2201 2225 :=
  Ranges.ofCheck 2201 24 (by native_decide)

private theorem part093 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 2225 2249 :=
  Ranges.ofCheck 2225 24 (by native_decide)

private theorem part094 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 2249 2273 :=
  Ranges.ofCheck 2249 24 (by native_decide)

private theorem part095 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 2273 2297 :=
  Ranges.ofCheck 2273 24 (by native_decide)

private theorem part096 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 2297 2320 :=
  Ranges.ofCheck 2297 23 (by native_decide)

private theorem part097 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 2320 2344 :=
  Ranges.ofCheck 2320 24 (by native_decide)

private theorem part098 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 2344 2368 :=
  Ranges.ofCheck 2344 24 (by native_decide)

private theorem part099 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 2368 2392 :=
  Ranges.ofCheck 2368 24 (by native_decide)

private theorem part100 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 2392 2416 :=
  Ranges.ofCheck 2392 24 (by native_decide)

private theorem part101 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 2416 2440 :=
  Ranges.ofCheck 2416 24 (by native_decide)

private theorem part102 : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 2440 2464 :=
  Ranges.ofCheck 2440 24 (by native_decide)

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atFormat 1962 2464 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append part082 part083) (Ranges.append part084 (Ranges.append part085 part086))) (Ranges.append (Ranges.append part087 part088) (Ranges.append part089 (Ranges.append part090 part091)))) (Ranges.append (Ranges.append (Ranges.append part092 part093) (Ranges.append part094 (Ranges.append part095 part096))) (Ranges.append (Ranges.append part097 (Ranges.append part098 part099)) (Ranges.append part100 (Ranges.append part101 part102)))))

end DiskCovering.N27.Classification.B15SingleTen.Formats.Group004
