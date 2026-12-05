module

public import DiskCovering.N21.Lower.Classification.SmallInnerGraphData
meta import DiskCovering.N21.Lower.Classification.SmallInnerGraphData

@[expose] public section

namespace DiskCovering.N21.Classification.SmallInnerGraph

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_k7_plain : check 7 false (initialLo 7) (initialHi 7) Data.k7_plain=true := by native_decide

end DiskCovering.N21.Classification.SmallInnerGraph
