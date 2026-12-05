module

public import DiskCovering.N27.Lower.B17.Posterior.Prefix.Group00
public import DiskCovering.N27.Lower.B17.Posterior.Prefix.Group01
public import DiskCovering.N27.Lower.B17.Posterior.Prefix.Group02

@[expose] public section

namespace DiskCovering.N27.Posterior.B17.Prefix

def certified : EndpointBlock.Block DiskCovering.N27.PhaseClosure.CompactSourcesKernel.prefixFamily := EndpointBlock.join [
  DiskCovering.N27.Posterior.B17.Prefix.Group00.certified,
  DiskCovering.N27.Posterior.B17.Prefix.Group01.certified,
  DiskCovering.N27.Posterior.B17.Prefix.Group02.certified
]

end DiskCovering.N27.Posterior.B17.Prefix
