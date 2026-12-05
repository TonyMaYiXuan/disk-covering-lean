module

public import DiskCovering.N27.Lower.B16.PhaseClosure.CompactSourcesFirst
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16FirstLinks

open PhaseClosure

def dArms := B16PrefixPath.arms CompactSources.firstData
def aArms := B16PrefixPath.arms CompactSources.firstAuxiliary

end DiskCovering.N27.Posterior.Product.B16FirstLinks
