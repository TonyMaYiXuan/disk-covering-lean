module

public import DiskCovering.N27.Lower.B16.Posterior.Support.Data.Part00
meta import DiskCovering.N27.Lower.B16.Posterior.Support.Data.Part00
public import DiskCovering.N27.Lower.Residual.Posterior.Bundle01
meta import DiskCovering.N27.Lower.Residual.Posterior.Bundle01
public import DiskCovering.N27.Lower.B16.Posterior.Support.Data.Part01
meta import DiskCovering.N27.Lower.B16.Posterior.Support.Data.Part01

@[expose] public section

section
namespace DiskCovering.N27.Lower.B16.Posterior.Support.Block000
open Data.Block000 (keys)
open Residual.Posterior (accepts)

theorem accepted : Residual.Posterior.EndpointBlock.accepts Residual.PhaseClosure.CompactSourcesKernel.supportFamily keys Data.Block000.code = true := by native_decide
def certified : Residual.Posterior.EndpointBlock.Block Residual.PhaseClosure.CompactSourcesKernel.supportFamily :=
  Residual.Posterior.EndpointBlock.checked (by decide) Residual.PhaseClosure.CompactSourcesKernel.supportFamily keys Data.Block000.code accepted

end DiskCovering.N27.Lower.B16.Posterior.Support.Block000
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Support.Block001
open Data.Block001 (keys)
open Residual.Posterior (accepts)

theorem accepted : Residual.Posterior.EndpointBlock.accepts Residual.PhaseClosure.CompactSourcesKernel.supportFamily keys Data.Block001.code = true := by native_decide
def certified : Residual.Posterior.EndpointBlock.Block Residual.PhaseClosure.CompactSourcesKernel.supportFamily :=
  Residual.Posterior.EndpointBlock.checked (by decide) Residual.PhaseClosure.CompactSourcesKernel.supportFamily keys Data.Block001.code accepted

end DiskCovering.N27.Lower.B16.Posterior.Support.Block001
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Support.Block002
open Data.Block002 (keys)
open Residual.Posterior (accepts)

theorem accepted : Residual.Posterior.EndpointBlock.accepts Residual.PhaseClosure.CompactSourcesKernel.supportFamily keys Data.Block002.code = true := by native_decide
def certified : Residual.Posterior.EndpointBlock.Block Residual.PhaseClosure.CompactSourcesKernel.supportFamily :=
  Residual.Posterior.EndpointBlock.checked (by decide) Residual.PhaseClosure.CompactSourcesKernel.supportFamily keys Data.Block002.code accepted

end DiskCovering.N27.Lower.B16.Posterior.Support.Block002
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Support.Block003
open Data.Block003 (keys)
open Residual.Posterior (accepts)

theorem accepted : Residual.Posterior.EndpointBlock.accepts Residual.PhaseClosure.CompactSourcesKernel.supportFamily keys Data.Block003.code = true := by native_decide
def certified : Residual.Posterior.EndpointBlock.Block Residual.PhaseClosure.CompactSourcesKernel.supportFamily :=
  Residual.Posterior.EndpointBlock.checked (by decide) Residual.PhaseClosure.CompactSourcesKernel.supportFamily keys Data.Block003.code accepted

end DiskCovering.N27.Lower.B16.Posterior.Support.Block003
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Support.Block004
open Data.Block004 (keys)
open Residual.Posterior (accepts)

theorem accepted : Residual.Posterior.EndpointBlock.accepts Residual.PhaseClosure.CompactSourcesKernel.supportFamily keys Data.Block004.code = true := by native_decide
def certified : Residual.Posterior.EndpointBlock.Block Residual.PhaseClosure.CompactSourcesKernel.supportFamily :=
  Residual.Posterior.EndpointBlock.checked (by decide) Residual.PhaseClosure.CompactSourcesKernel.supportFamily keys Data.Block004.code accepted

end DiskCovering.N27.Lower.B16.Posterior.Support.Block004
end
