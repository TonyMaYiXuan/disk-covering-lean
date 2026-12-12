module

public import DiskCovering.N27.Lower.B15.K11.Single.Bundle00
meta import DiskCovering.N27.Lower.B15.K11.Single.Bundle00
public import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges

@[expose] public section

section


namespace DiskCovering.N27.Lower.B15.K11.Single.Domains.Classification.B15SingleEleven.Part00Batch
open DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven (atDomain)

private theorem checkedAll : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.atDomain 0 1524 :=
  Residual.Posterior.Product.Ranges.ofCheck 0 1524 (by native_decide)

end DiskCovering.N27.Lower.B15.K11.Single.Domains.Classification.B15SingleEleven.Part00Batch
end

section


namespace DiskCovering.N27.Lower.B15.K11.Single.Domains.Classification.B15SingleEleven.Group000
open DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven (atDomain)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.atDomain 0 500 :=
  fun i _ _ => DiskCovering.N27.Lower.B15.K11.Single.Domains.Classification.B15SingleEleven.Part00Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K11.Single.Domains.Classification.B15SingleEleven.Group000
end

section


namespace DiskCovering.N27.Lower.B15.K11.Single.Domains.Classification.B15SingleEleven.Group001
open DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven (atDomain)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.atDomain 500 1024 :=
  fun i _ _ => DiskCovering.N27.Lower.B15.K11.Single.Domains.Classification.B15SingleEleven.Part00Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K11.Single.Domains.Classification.B15SingleEleven.Group001
end

section


namespace DiskCovering.N27.Lower.B15.K11.Single.Domains.Classification.B15SingleEleven.Group002
open DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven (atDomain)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.atDomain 1024 1524 :=
  fun i _ _ => DiskCovering.N27.Lower.B15.K11.Single.Domains.Classification.B15SingleEleven.Part00Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K11.Single.Domains.Classification.B15SingleEleven.Group002
end
