module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Data
meta import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Data
import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.WordChecks
meta import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.WordChecks
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B15SingleEleven.Words.Group016

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atWord 9209 9785 :=
  Ranges.ofCheck 9209 576 (by
    rw [← DiskCovering.N27.Classification.B15SingleEleven.checkWordRange_eq]
    native_decide)

end DiskCovering.N27.Classification.B15SingleEleven.Words.Group016
