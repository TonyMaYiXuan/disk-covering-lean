module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Data
meta import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Data
import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.WordChecks
meta import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.WordChecks
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B15SingleTen.Words.Group004

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atWord 1962 2464 :=
  Ranges.ofCheck 1962 502 (by
    rw [← DiskCovering.N27.Classification.B15SingleTen.checkWordRange_eq]
    native_decide)

end DiskCovering.N27.Classification.B15SingleTen.Words.Group004
