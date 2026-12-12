module

public import DiskCovering.N27.Lower.B15.K11.Single.Bundle00
meta import DiskCovering.N27.Lower.B15.K11.Single.Bundle00
public import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.B15.K11.Single.Bundle01

@[expose] public section

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Part03Batch
open DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven (atWord checkWordRange_eq)

private theorem checkedAll : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.atWord 8058 11512 :=
  Residual.Posterior.Product.Ranges.ofCheck 8058 3454 (by
    rw [← DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.checkWordRange_eq]
    native_decide)

end DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Part03Batch
end

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group014
open DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven (atWord)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.atWord 8058 8634 :=
  fun i _ _ => DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Part03Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group014
end

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group015
open DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven (atWord)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.atWord 8634 9209 :=
  fun i _ _ => DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Part03Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group015
end

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group016
open DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven (atWord)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.atWord 9209 9785 :=
  fun i _ _ => DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Part03Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group016
end

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group017
open DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven (atWord)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.atWord 9785 10361 :=
  fun i _ _ => DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Part03Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group017
end

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group018
open DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven (atWord)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.atWord 10361 10936 :=
  fun i _ _ => DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Part03Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group018
end

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group019
open DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven (atWord)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.atWord 10936 11512 :=
  fun i _ _ => DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Part03Batch.checkedAll i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K11.Single.Words.Classification.B15SingleEleven.Group019
end
