module

public import DiskCovering.N27.Lower.Residual.SourcePathDomain
meta import DiskCovering.N27.Lower.Residual.SourcePathDomain

@[expose] public section


/-! The cyclic coefficient identity is shared by all sixteen-owner sources. -/
namespace DiskCovering.N27.Lower.Residual.SourcePathDomain.Cyclic
set_option maxHeartbeats 0

theorem check_sixteen : check 16 = true := by native_decide

end DiskCovering.N27.Lower.Residual.SourcePathDomain.Cyclic
