module

public import DiskCovering.N29.Lower.Residual.ChordCutExit
meta import DiskCovering.N29.Lower.Residual.ChordCutExit

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Cut

/- The full on-demand acceptance target. The representative slice loads
only ReceiverChordCutPrice and evaluates a single physical tariff row. -/
set_option maxHeartbeats 0 in
theorem all_checks : Checks := by
  unfold Checks
  native_decide

end DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Cut
