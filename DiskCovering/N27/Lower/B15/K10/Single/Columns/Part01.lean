module

public import DiskCovering.N27.Lower.B15.K10.Single.Bundle00
meta import DiskCovering.N27.Lower.B15.K10.Single.Bundle00
public import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges

@[expose] public section

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K10.Single.Columns.Classification.B15SingleTen.Part01Batch
open DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen (atColumn)

private theorem checkedAll : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atColumn 7432 8008 :=
  Residual.Posterior.Product.Ranges.ofCheck 7432 576 (by native_decide)

end DiskCovering.N27.Lower.B15.K10.Single.Columns.Classification.B15SingleTen.Part01Batch
end

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K10.Single.Columns.Classification.B15SingleTen.Group013
open DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen (atColumn)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atColumn 7432 8008 :=
  fun i _ _ => DiskCovering.N27.Lower.B15.K10.Single.Columns.Classification.B15SingleTen.Part01Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.Single.Columns.Classification.B15SingleTen.Group013
end
