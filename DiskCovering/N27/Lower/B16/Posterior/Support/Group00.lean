module

public import DiskCovering.N27.Lower.B16.Posterior.Support.Block000
public import DiskCovering.N27.Lower.B16.Posterior.Support.Block001
public import DiskCovering.N27.Lower.B16.Posterior.Support.Block002
public import DiskCovering.N27.Lower.B16.Posterior.Support.Block003
public import DiskCovering.N27.Lower.B16.Posterior.Support.Block004
public import DiskCovering.N27.Lower.B16.Posterior.Support.Block005
public import DiskCovering.N27.Lower.B16.Posterior.Support.Block006
public import DiskCovering.N27.Lower.B16.Posterior.Support.Block007
public import DiskCovering.N27.Lower.B16.Posterior.Support.Block008

@[expose] public section

namespace DiskCovering.N27.Posterior.B16.Support.Group00

def certified : EndpointBlock.Block DiskCovering.N27.PhaseClosure.CompactSourcesKernel.supportFamily := EndpointBlock.join [
  DiskCovering.N27.Posterior.B16.Support.Block000.certified,
  DiskCovering.N27.Posterior.B16.Support.Block001.certified,
  DiskCovering.N27.Posterior.B16.Support.Block002.certified,
  DiskCovering.N27.Posterior.B16.Support.Block003.certified,
  DiskCovering.N27.Posterior.B16.Support.Block004.certified,
  DiskCovering.N27.Posterior.B16.Support.Block005.certified,
  DiskCovering.N27.Posterior.B16.Support.Block006.certified,
  DiskCovering.N27.Posterior.B16.Support.Block007.certified,
  DiskCovering.N27.Posterior.B16.Support.Block008.certified
]

end DiskCovering.N27.Posterior.B16.Support.Group00
