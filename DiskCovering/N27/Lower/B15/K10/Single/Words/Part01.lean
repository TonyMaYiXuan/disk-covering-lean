module

public import DiskCovering.N27.Lower.B15.K10.Single.Bundle00
meta import DiskCovering.N27.Lower.B15.K10.Single.Bundle00
meta import DiskCovering.N27.Lower.B15.K10.Single.Bundle01
public import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges

@[expose] public section

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K10.Single.Words.Classification.B15SingleTen.Group005
open DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen (atWord checkWordRange_eq)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.atWord 2464 2967 :=
  Residual.Posterior.Product.Ranges.ofCheck 2464 503 (by
    rw [← DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.checkWordRange_eq]
    native_decide)

end DiskCovering.N27.Lower.B15.K10.Single.Words.Classification.B15SingleTen.Group005
end
