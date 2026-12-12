module

public import DiskCovering.N27.Lower.Residual.Posterior.Bundle01
public import DiskCovering.N27.Lower.B16.Posterior.First.Block000
public import DiskCovering.N27.Lower.B16.Posterior.First.Block001
public import DiskCovering.N27.Lower.B16.Posterior.First.Block002
public import DiskCovering.N27.Lower.B16.Posterior.First.Block003
public import DiskCovering.N27.Lower.B16.Posterior.First.Block004
public import DiskCovering.N27.Lower.B16.Posterior.First.Block005
public import DiskCovering.N27.Lower.B16.Posterior.First.Block006
public import DiskCovering.N27.Lower.B16.Posterior.First.Block007
public import DiskCovering.N27.Lower.B16.Posterior.First.Block008
public import DiskCovering.N27.Lower.B16.Posterior.First.Block009
public import DiskCovering.N27.Lower.B16.Posterior.First.Block010
public import DiskCovering.N27.Lower.B16.Posterior.First.Block011
public import DiskCovering.N27.Lower.B16.Posterior.First.Block012
public import DiskCovering.N27.Lower.B16.Posterior.First.Block013
public import DiskCovering.N27.Lower.B16.Posterior.First.Block014
public import DiskCovering.N27.Lower.B16.Posterior.First.Block015
public import DiskCovering.N27.Lower.B16.Posterior.First.Block016
public import DiskCovering.N27.Lower.B16.Posterior.First.Block017
public import DiskCovering.N27.Lower.B16.Posterior.First.Block018

@[expose] public section

namespace DiskCovering.N27.Lower.B16.Posterior.First

def certified : Residual.Posterior.EndpointBlock.Block Residual.PhaseClosure.CompactSourcesKernel.firstFamily := Residual.Posterior.EndpointBlock.join [
  Block000.certified,
  Block001.certified,
  Block002.certified,
  Block003.certified,
  Block004.certified,
  Block005.certified,
  Block006.certified,
  Block007.certified,
  Block008.certified,
  Block009.certified,
  Block010.certified,
  Block011.certified,
  Block012.certified,
  Block013.certified,
  Block014.certified,
  Block015.certified,
  Block016.certified,
  Block017.certified,
  Block018.certified
]

end DiskCovering.N27.Lower.B16.Posterior.First
