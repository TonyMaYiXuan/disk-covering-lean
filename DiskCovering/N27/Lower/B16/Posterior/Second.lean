module

public import DiskCovering.N27.Lower.B16.Posterior.Second.Group00
public import DiskCovering.N27.Lower.B16.Posterior.Second.Group01
public import DiskCovering.N27.Lower.B16.Posterior.Second.Group02
public import DiskCovering.N27.Lower.B16.Posterior.Second.Group03

@[expose] public section

namespace DiskCovering.N27.Posterior.B16.Second

def certified : EndpointBlock.Block DiskCovering.N27.PhaseClosure.CompactSourcesKernel.secondFamily := EndpointBlock.join [
  DiskCovering.N27.Posterior.B16.Second.Group00.certified,
  DiskCovering.N27.Posterior.B16.Second.Group01.certified,
  DiskCovering.N27.Posterior.B16.Second.Group02.certified,
  DiskCovering.N27.Posterior.B16.Second.Group03.certified
]

end DiskCovering.N27.Posterior.B16.Second
