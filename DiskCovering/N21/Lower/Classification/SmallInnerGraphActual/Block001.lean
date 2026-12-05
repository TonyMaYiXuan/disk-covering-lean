module

public import DiskCovering.N21.Lower.Classification.SmallInnerGraphData
meta import DiskCovering.N21.Lower.Classification.SmallInnerGraphData

@[expose] public section

namespace DiskCovering.N21.Classification.SmallInnerGraph

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_k8_plain : check 8 false (initialLo 8) (initialHi 8) Data.k8_plain=true := by native_decide

end DiskCovering.N21.Classification.SmallInnerGraph
