module

public import DiskCovering.N25.Lower.Classification.B16CoreData
meta import DiskCovering.N25.Lower.Classification.B16CoreData

@[expose] public section

/-! Actual chord-count shard 4; full model and same certificate. -/
namespace DiskCovering.N25.Lower.Classification.B16CoreChecks
open DiskCovering.N25.Lower.Classification.B16CoreModel DiskCovering.N25.Lower.Classification.B16CoreData
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem degree4 : checkDegree actual 4 = true := by native_decide
end DiskCovering.N25.Lower.Classification.B16CoreChecks
