module

public import DiskCovering.N27.Lower.B17.Posterior.Product.MapInputs
meta import DiskCovering.N27.Lower.B17.Posterior.Product.MapInputs
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.MapWheel.Group000

private theorem part000 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.wheelAt 0 12 :=
  Ranges.ofCheck 0 12 (by native_decide)

theorem valid : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.wheelAt 0 12 :=
  part000

end DiskCovering.N27.Posterior.Product.MapWheel.Group000
