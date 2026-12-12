module

public import DiskCovering.N27.Lower.B16.OneDeep.Masks.Bundle00
meta import DiskCovering.N27.Lower.B16.OneDeep.Masks.Bundle00
public import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges

@[expose] public section

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B16.OneDeep.Masks.GraphChecks.Classification.B16OneDeepMasks.Group002
open DiskCovering.N27.Lower.B16.OneDeep.Masks.Classification.B16OneDeepMasks (actual)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B16.OneDeep.Masks.Classification.B16OneDeepMasks.actual.check 1001 1501 :=
  Residual.Posterior.Product.Ranges.ofCheck 1001 500 (by native_decide)

end DiskCovering.N27.Lower.B16.OneDeep.Masks.GraphChecks.Classification.B16OneDeepMasks.Group002
end

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B16.OneDeep.Masks.GraphChecks.Classification.B16OneDeepMasks.Group003
open DiskCovering.N27.Lower.B16.OneDeep.Masks.Classification.B16OneDeepMasks (actual)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B16.OneDeep.Masks.Classification.B16OneDeepMasks.actual.check 1501 2002 :=
  Residual.Posterior.Product.Ranges.ofCheck 1501 501 (by native_decide)

end DiskCovering.N27.Lower.B16.OneDeep.Masks.GraphChecks.Classification.B16OneDeepMasks.Group003
end
