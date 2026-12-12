module

public import DiskCovering.N27.Lower.B16.OneDeep.Masks.Bundle00
meta import DiskCovering.N27.Lower.B16.OneDeep.Masks.Bundle00
public import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges

@[expose] public section

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B16.OneDeep.Masks.GraphChecks.Classification.B16OneDeepMasks.Group000
open DiskCovering.N27.Lower.B16.OneDeep.Masks.Classification.B16OneDeepMasks (actual)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B16.OneDeep.Masks.Classification.B16OneDeepMasks.actual.check 0 500 :=
  Residual.Posterior.Product.Ranges.ofCheck 0 500 (by native_decide)

end DiskCovering.N27.Lower.B16.OneDeep.Masks.GraphChecks.Classification.B16OneDeepMasks.Group000
end

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B16.OneDeep.Masks.GraphChecks.Classification.B16OneDeepMasks.Group001
open DiskCovering.N27.Lower.B16.OneDeep.Masks.Classification.B16OneDeepMasks (actual)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B16.OneDeep.Masks.Classification.B16OneDeepMasks.actual.check 500 1001 :=
  Residual.Posterior.Product.Ranges.ofCheck 500 501 (by native_decide)

end DiskCovering.N27.Lower.B16.OneDeep.Masks.GraphChecks.Classification.B16OneDeepMasks.Group001
end
