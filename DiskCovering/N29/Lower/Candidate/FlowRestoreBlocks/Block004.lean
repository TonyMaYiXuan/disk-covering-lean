module

public import DiskCovering.N29.Lower.Candidate.FlowRestoreRange
meta import DiskCovering.N29.Lower.Candidate.FlowRestoreRange

@[expose] public section

namespace DiskCovering.N29.Lower.Candidate.FlowRestoreBlocks.FlowRoot.Colex.Block004
open DiskCovering.N29.Lower.Candidate.FlowRoot.Colex (checkRestorationRange)

set_option maxHeartbeats 0 in
theorem checked : checkRestorationRange 40000 10000 = true := by
  native_decide

end DiskCovering.N29.Lower.Candidate.FlowRestoreBlocks.FlowRoot.Colex.Block004
