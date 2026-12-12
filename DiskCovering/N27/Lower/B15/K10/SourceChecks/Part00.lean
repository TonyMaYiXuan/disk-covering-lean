module

public import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.N27.Lower.B15.K10.LayerData
meta import DiskCovering.Exact.Certificate.FiniteRangeCheck
meta import DiskCovering.N27.Lower.B15.K10.LayerData

@[expose] public section

section
namespace DiskCovering.N27.Lower.B15.K10.SourceChecks.Classification.B15TenSourceChecks
open DiskCovering.N27.Lower.Residual

/-- The original actual predicate. Only its evaluation is batched. -/
def gate (i : Fin 14767) : Bool := (DiskCovering.N27.Lower.B15.K10.Classification.B15TenLayerData.table.source i).check DiskCovering.N27.Lower.B15.K10.Classification.B15TenLayerData.table.paths

end DiskCovering.N27.Lower.B15.K10.SourceChecks.Classification.B15TenSourceChecks
end

section
namespace DiskCovering.N27.Lower.B15.K10.SourceChecks.Classification.B15TenSourceChecks.Block000
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Original indices [0, 4096); padding is outside Fin 14767. -/
theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.SourceChecks.Classification.B15TenSourceChecks.gate 0 4096 = true := by
  native_decide

end DiskCovering.N27.Lower.B15.K10.SourceChecks.Classification.B15TenSourceChecks.Block000
end

section
namespace DiskCovering.N27.Lower.B15.K10.SourceChecks.Classification.B15TenSourceChecks.Block001
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Original indices [4096, 8192); padding is outside Fin 14767. -/
theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.SourceChecks.Classification.B15TenSourceChecks.gate 4096 4096 = true := by
  native_decide

end DiskCovering.N27.Lower.B15.K10.SourceChecks.Classification.B15TenSourceChecks.Block001
end

section
namespace DiskCovering.N27.Lower.B15.K10.SourceChecks.Classification.B15TenSourceChecks.Block002
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Original indices [8192, 12288); padding is outside Fin 14767. -/
theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.SourceChecks.Classification.B15TenSourceChecks.gate 8192 4096 = true := by
  native_decide

end DiskCovering.N27.Lower.B15.K10.SourceChecks.Classification.B15TenSourceChecks.Block002
end
