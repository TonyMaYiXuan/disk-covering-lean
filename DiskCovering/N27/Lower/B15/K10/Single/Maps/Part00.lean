module

public import DiskCovering.N27.Lower.B15.K10.Single.Bundle00
meta import DiskCovering.N27.Lower.B15.K10.Single.Bundle00
public import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges

@[expose] public section

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Part00Batch
open DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen (atMap)

private theorem checkedAll : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atMap 0 3158 :=
  Residual.Posterior.Product.Ranges.ofCheck 0 3158 (by native_decide)

end DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Part00Batch
end

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Group000
open DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen (atMap)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atMap 0 526 :=
  fun i _ _ => DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Part00Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Group000
end

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Group001
open DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen (atMap)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atMap 526 1052 :=
  fun i _ _ => DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Part00Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Group001
end

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Group002
open DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen (atMap)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atMap 1052 1579 :=
  fun i _ _ => DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Part00Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Group002
end

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Group003
open DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen (atMap)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atMap 1579 2105 :=
  fun i _ _ => DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Part00Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Group003
end

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Group004
open DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen (atMap)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atMap 2105 2632 :=
  fun i _ _ => DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Part00Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Group004
end

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Group005
open DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen (atMap)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atMap 2632 3158 :=
  fun i _ _ => DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Part00Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Group005
end
