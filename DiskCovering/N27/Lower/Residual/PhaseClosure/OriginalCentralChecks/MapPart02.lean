module

public import DiskCovering.Exact.Certificate.FiniteRangeCheck
meta import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralData
meta import DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralData

@[expose] public section

section
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralChecks
open DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralData
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem mapPart02Check : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow 4480 2240 = true := by native_decide

end DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralChecks
end
