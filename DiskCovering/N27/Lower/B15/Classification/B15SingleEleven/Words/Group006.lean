module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Data
meta import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Data
import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.WordChecks
meta import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.WordChecks
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B15SingleEleven.Words.Group006

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atWord 3453 4029 :=
  Ranges.ofCheck 3453 576 (by
    rw [← DiskCovering.N27.Classification.B15SingleEleven.checkWordRange_eq]
    native_decide)

end DiskCovering.N27.Classification.B15SingleEleven.Words.Group006
