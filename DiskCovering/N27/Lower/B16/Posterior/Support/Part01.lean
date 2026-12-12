module

public import DiskCovering.N27.Lower.B16.Posterior.Support.Data.Part01
meta import DiskCovering.N27.Lower.B16.Posterior.Support.Data.Part01
public import DiskCovering.N27.Lower.Residual.Posterior.Bundle01
meta import DiskCovering.N27.Lower.Residual.Posterior.Bundle01
public import DiskCovering.N27.Lower.B16.Posterior.Support.Data.Part02
meta import DiskCovering.N27.Lower.B16.Posterior.Support.Data.Part02

@[expose] public section

section
namespace DiskCovering.N27.Lower.B16.Posterior.Support.Block005
open Data.Block005 (keys)
open Residual.Posterior (accepts)

theorem accepted : Residual.Posterior.EndpointBlock.accepts Residual.PhaseClosure.CompactSourcesKernel.supportFamily keys Data.Block005.code = true := by native_decide
def certified : Residual.Posterior.EndpointBlock.Block Residual.PhaseClosure.CompactSourcesKernel.supportFamily :=
  Residual.Posterior.EndpointBlock.checked (by decide) Residual.PhaseClosure.CompactSourcesKernel.supportFamily keys Data.Block005.code accepted

end DiskCovering.N27.Lower.B16.Posterior.Support.Block005
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Support.Block006
open Data.Block006 (keys)
open Residual.Posterior (accepts)

theorem accepted : Residual.Posterior.EndpointBlock.accepts Residual.PhaseClosure.CompactSourcesKernel.supportFamily keys Data.Block006.code = true := by native_decide
def certified : Residual.Posterior.EndpointBlock.Block Residual.PhaseClosure.CompactSourcesKernel.supportFamily :=
  Residual.Posterior.EndpointBlock.checked (by decide) Residual.PhaseClosure.CompactSourcesKernel.supportFamily keys Data.Block006.code accepted

end DiskCovering.N27.Lower.B16.Posterior.Support.Block006
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Support.Block007
open Data.Block007 (keys)
open Residual.Posterior (accepts)

theorem accepted : Residual.Posterior.EndpointBlock.accepts Residual.PhaseClosure.CompactSourcesKernel.supportFamily keys Data.Block007.code = true := by native_decide
def certified : Residual.Posterior.EndpointBlock.Block Residual.PhaseClosure.CompactSourcesKernel.supportFamily :=
  Residual.Posterior.EndpointBlock.checked (by decide) Residual.PhaseClosure.CompactSourcesKernel.supportFamily keys Data.Block007.code accepted

end DiskCovering.N27.Lower.B16.Posterior.Support.Block007
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Support.Block008
open Data.Block008 (keys)
open Residual.Posterior (accepts)

theorem accepted : Residual.Posterior.EndpointBlock.accepts Residual.PhaseClosure.CompactSourcesKernel.supportFamily keys Data.Block008.code = true := by native_decide
def certified : Residual.Posterior.EndpointBlock.Block Residual.PhaseClosure.CompactSourcesKernel.supportFamily :=
  Residual.Posterior.EndpointBlock.checked (by decide) Residual.PhaseClosure.CompactSourcesKernel.supportFamily keys Data.Block008.code accepted

end DiskCovering.N27.Lower.B16.Posterior.Support.Block008
end
