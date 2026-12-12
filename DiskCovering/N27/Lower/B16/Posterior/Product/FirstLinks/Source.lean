module

public import DiskCovering.N27.Lower.B16.PhaseClosure.CompactSourcesFirst
public import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle00

@[expose] public section

namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks

open Residual.PhaseClosure DiskCovering.N27.Lower.B16.PhaseClosure

def dArms := DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.arms Residual.PhaseClosure.CompactSources.firstData
def aArms := DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.arms Residual.PhaseClosure.CompactSources.firstAuxiliary

end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks
