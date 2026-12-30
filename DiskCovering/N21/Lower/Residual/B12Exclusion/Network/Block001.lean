module

public import DiskCovering.N21.Lower.Residual.B12Data
meta import DiskCovering.N21.Lower.Residual.B12Data

@[expose] public section

namespace DiskCovering.N21.Lower.Residual.B12Exclusion.Network

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem network1_checked : DiskCovering.N21.Lower.Residual.Network.check (DiskCovering.N21.Lower.Residual.B12Data.roleCertificate 1) = true := by
  native_decide

end DiskCovering.N21.Lower.Residual.B12Exclusion.Network
