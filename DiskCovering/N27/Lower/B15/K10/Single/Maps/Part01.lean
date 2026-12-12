module

public import DiskCovering.N27.Lower.B15.K10.Single.Bundle00
meta import DiskCovering.N27.Lower.B15.K10.Single.Bundle00
public import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges

@[expose] public section

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Part01Batch
open DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen (atMap)

private theorem checkedAll : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atMap 3158 3709 :=
  Residual.Posterior.Product.Ranges.ofCheck 3158 551 (by native_decide)

end DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Part01Batch
end

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Group006
open DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen (atMap)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atMap 3158 3709 :=
  fun i _ _ => DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Part01Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.Single.Maps.Classification.B15SingleTen.Group006
end
