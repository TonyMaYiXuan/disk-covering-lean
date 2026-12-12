module

public import DiskCovering.N21.Lower.Classification.SixDisk.Data
meta import DiskCovering.N21.Lower.Classification.SixDisk.Data

@[expose] public section

namespace DiskCovering.N21.Lower.Classification.SixDisk.Actual

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fan_network_check : Residual.Network.check Data.Fan.network = true := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path_network_check : Residual.Network.check Data.Path.network = true := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ears_network_check : Residual.Network.check Data.Ears.network = true := by
  native_decide

end DiskCovering.N21.Lower.Classification.SixDisk.Actual
