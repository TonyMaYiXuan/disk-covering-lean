module

public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Model
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Data
meta import DiskCovering.N25.Lower.B16.EdgeEnvelope.Data

@[expose] public section

namespace DiskCovering.N25.B16.EdgeEnvelope.Block000

theorem actual_check : (Plane.check) (entry000) = true := by
  native_decide

end DiskCovering.N25.B16.EdgeEnvelope.Block000
