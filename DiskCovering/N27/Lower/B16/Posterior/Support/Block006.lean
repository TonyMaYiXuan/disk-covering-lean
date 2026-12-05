module

public import DiskCovering.N27.Lower.B16.Posterior.Support.Block006.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Support.Block006.Data
public import DiskCovering.N27.Lower.Posterior.EndpointBlock
meta import DiskCovering.N27.Lower.Posterior.EndpointBlock

@[expose] public section

namespace DiskCovering.N27.Posterior.B16.Support.Block006

theorem accepted : EndpointBlock.accepts DiskCovering.N27.PhaseClosure.CompactSourcesKernel.supportFamily keys code = true := by native_decide
def certified : EndpointBlock.Block DiskCovering.N27.PhaseClosure.CompactSourcesKernel.supportFamily :=
  EndpointBlock.checked (by decide) DiskCovering.N27.PhaseClosure.CompactSourcesKernel.supportFamily keys code accepted

end DiskCovering.N27.Posterior.B16.Support.Block006
