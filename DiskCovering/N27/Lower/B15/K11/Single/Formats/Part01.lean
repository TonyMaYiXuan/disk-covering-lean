module

public import DiskCovering.N27.Lower.B15.K11.Single.Bundle00
meta import DiskCovering.N27.Lower.B15.K11.Single.Bundle00
public import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges

@[expose] public section

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K11.Single.Formats.Classification.B15SingleEleven.Part01Batch
open DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven (atFormat)

private theorem checkedAll : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.atFormat 11512 12088 :=
  Residual.Posterior.Product.Ranges.ofCheck 11512 576 (by native_decide)

end DiskCovering.N27.Lower.B15.K11.Single.Formats.Classification.B15SingleEleven.Part01Batch
end

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K11.Single.Formats.Classification.B15SingleEleven.Group020
open DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven (atFormat)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.atFormat 11512 12088 :=
  fun i _ _ => DiskCovering.N27.Lower.B15.K11.Single.Formats.Classification.B15SingleEleven.Part01Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K11.Single.Formats.Classification.B15SingleEleven.Group020
end
