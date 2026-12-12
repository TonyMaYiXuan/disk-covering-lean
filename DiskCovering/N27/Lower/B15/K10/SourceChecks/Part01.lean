module

public import DiskCovering.N27.Lower.B15.K10.SourceChecks.Part00
meta import DiskCovering.N27.Lower.B15.K10.SourceChecks.Part00

@[expose] public section

section
namespace DiskCovering.N27.Lower.B15.K10.SourceChecks.Classification.B15TenSourceChecks.Block003
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Original indices [12288, 14767); padding is outside Fin 14767. -/
theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.SourceChecks.Classification.B15TenSourceChecks.gate 12288 4096 = true := by
  native_decide

end DiskCovering.N27.Lower.B15.K10.SourceChecks.Classification.B15TenSourceChecks.Block003
end
