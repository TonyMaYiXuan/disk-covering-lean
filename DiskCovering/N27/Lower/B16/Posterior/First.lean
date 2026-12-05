module

public import DiskCovering.N27.Lower.B16.Posterior.First.Group00
public import DiskCovering.N27.Lower.B16.Posterior.First.Group01

@[expose] public section

namespace DiskCovering.N27.Posterior.B16.First

def certified : EndpointBlock.Block DiskCovering.N27.PhaseClosure.CompactSourcesKernel.firstFamily := EndpointBlock.join [
  DiskCovering.N27.Posterior.B16.First.Group00.certified,
  DiskCovering.N27.Posterior.B16.First.Group01.certified
]

end DiskCovering.N27.Posterior.B16.First
