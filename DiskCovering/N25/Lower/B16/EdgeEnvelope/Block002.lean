module

public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Model
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Data
meta import DiskCovering.N25.Lower.B16.EdgeEnvelope.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B16.EdgeEnvelope.Block002

theorem actual_check : (DiskCovering.N25.Lower.B16.EdgeEnvelope.Plane.check) (entry002) = true := by
  native_decide

end DiskCovering.N25.Lower.B16.EdgeEnvelope.Block002
