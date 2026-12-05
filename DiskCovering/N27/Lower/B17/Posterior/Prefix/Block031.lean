module

public import DiskCovering.N27.Lower.B17.Posterior.Prefix.Block031.Data
meta import DiskCovering.N27.Lower.B17.Posterior.Prefix.Block031.Data
public import DiskCovering.N27.Lower.Posterior.EndpointBlock
meta import DiskCovering.N27.Lower.Posterior.EndpointBlock

@[expose] public section

namespace DiskCovering.N27.Posterior.B17.Prefix.Block031

theorem accepted : EndpointBlock.accepts DiskCovering.N27.PhaseClosure.CompactSourcesKernel.prefixFamily keys code = true := by native_decide
def certified : EndpointBlock.Block DiskCovering.N27.PhaseClosure.CompactSourcesKernel.prefixFamily :=
  EndpointBlock.checked (by decide) DiskCovering.N27.PhaseClosure.CompactSourcesKernel.prefixFamily keys code accepted

end DiskCovering.N27.Posterior.B17.Prefix.Block031
