module

public import DiskCovering.N27.Lower.B17.Posterior.Product.Bundle00
meta import DiskCovering.N27.Lower.B17.Posterior.Product.Bundle00
public import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges

@[expose] public section

namespace DiskCovering.N27.Lower.B17.Posterior.Product.MapWheel.Group000

private theorem part000 : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B17.Posterior.Product.MapInputs.wheelAt 0 12 :=
  Residual.Posterior.Product.Ranges.ofCheck 0 12 (by native_decide)

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B17.Posterior.Product.MapInputs.wheelAt 0 12 :=
  part000

end DiskCovering.N27.Lower.B17.Posterior.Product.MapWheel.Group000
