module

public import DiskCovering.N21.Lower.Classification.SmallInnerGraphData
meta import DiskCovering.N21.Lower.Classification.SmallInnerGraphData

@[expose] public section

namespace DiskCovering.N21.Classification.SmallInnerGraph

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_k6_extra : check 6 true (initialLo 6) (initialHi 7) Data.k6_extra=true := by native_decide

end DiskCovering.N21.Classification.SmallInnerGraph
