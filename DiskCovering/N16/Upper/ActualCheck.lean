module

public import DiskCovering.N16.Upper.Checker
meta import DiskCovering.N16.Upper.Checker

@[expose] public section

namespace DiskCovering.N16.Upper.Checker

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem actual_check : check = true := by native_decide

end DiskCovering.N16.Upper.Checker

namespace DiskCovering.N16.Upper

theorem actual_covers : covers 16 centers radius :=
  check_sound Checker.actual_check

end DiskCovering.N16.Upper
