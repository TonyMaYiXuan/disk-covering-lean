module

public import DiskCovering.N27.Lower.B16.PhaseClosure.CompactSourcesSecond
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondLinks

open PhaseClosure

def dArms := B16PrefixPath.arms CompactSources.secondData
def aArms := B16PrefixPath.arms CompactSources.secondAuxiliary

end DiskCovering.N27.Posterior.Product.B16SecondLinks
