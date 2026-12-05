module

public import DiskCovering.N21.Lower.Classification.SmallInnerGraphData
meta import DiskCovering.N21.Lower.Classification.SmallInnerGraphData

@[expose] public section

namespace DiskCovering.N21.Classification.SmallInnerGraph

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_k8_extra : check 8 true (initialLo 8) (initialHi 9) Data.k8_extra=true := by native_decide

end DiskCovering.N21.Classification.SmallInnerGraph
