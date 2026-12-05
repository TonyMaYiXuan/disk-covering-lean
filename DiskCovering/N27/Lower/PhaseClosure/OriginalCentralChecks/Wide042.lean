module

public import DiskCovering.Exact.Certificate.FiniteRangeCheck
meta import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.N27.Lower.PhaseClosure.OriginalCentralData
meta import DiskCovering.N27.Lower.PhaseClosure.OriginalCentralData

@[expose] public section


namespace DiskCovering.N27.PhaseClosure.OriginalCentralChecks
open OriginalCentralData
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem wideBlock042 : TwoDeepCatalogue.blockCheck TwoDeepCatalogueData.entries 42 = true := by native_decide

end DiskCovering.N27.PhaseClosure.OriginalCentralChecks
