module

public import DiskCovering.N27.Lower.B16.Posterior.Second.Block041.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Second.Block041.Data
public import DiskCovering.N27.Lower.Posterior.EndpointBlock
meta import DiskCovering.N27.Lower.Posterior.EndpointBlock

@[expose] public section

namespace DiskCovering.N27.Posterior.B16.Second.Block041

theorem accepted : EndpointBlock.accepts DiskCovering.N27.PhaseClosure.CompactSourcesKernel.secondFamily keys code = true := by native_decide
def certified : EndpointBlock.Block DiskCovering.N27.PhaseClosure.CompactSourcesKernel.secondFamily :=
  EndpointBlock.checked (by decide) DiskCovering.N27.PhaseClosure.CompactSourcesKernel.secondFamily keys code accepted

end DiskCovering.N27.Posterior.B16.Second.Block041
