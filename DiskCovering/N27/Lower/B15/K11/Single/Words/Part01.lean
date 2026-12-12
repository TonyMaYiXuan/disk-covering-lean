module

public import DiskCovering.N27.Lower.B15.K11.Single.Bundle00
meta import DiskCovering.N27.Lower.B15.K11.Single.Bundle00
meta import DiskCovering.N27.Lower.B15.K11.Single.Bundle01
public import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges

@[expose] public section

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group020
open DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven (atWord checkWordRange_eq)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.atWord 11512 12088 :=
  Residual.Posterior.Product.Ranges.ofCheck 11512 576 (by
    rw [← DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.checkWordRange_eq]
    native_decide)

end DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group020
end
