module

public import DiskCovering.N27.Lower.B15.K10.Single.Bundle00
meta import DiskCovering.N27.Lower.B15.K10.Single.Bundle00
public import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges

@[expose] public section

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K10.Single.Formats.Classification.B15SingleTen.Part00Batch
open DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen (atFormat)

private theorem checkedAll : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atFormat 0 478 :=
  Residual.Posterior.Product.Ranges.ofCheck 0 478 (by native_decide)

end DiskCovering.N27.Lower.B15.K10.Single.Formats.Classification.B15SingleTen.Part00Batch
end

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K10.Single.Formats.Classification.B15SingleTen.Group000
open DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen (atFormat)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atFormat 0 478 :=
  fun i _ _ => DiskCovering.N27.Lower.B15.K10.Single.Formats.Classification.B15SingleTen.Part00Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.Single.Formats.Classification.B15SingleTen.Group000
end
