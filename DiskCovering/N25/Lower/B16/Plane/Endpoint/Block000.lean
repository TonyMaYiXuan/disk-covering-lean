module

public import DiskCovering.N25.Lower.B16.LensEnvelope.Model
public import DiskCovering.N25.Lower.B16.Plane.Endpoint.Data
meta import DiskCovering.N25.Lower.B16.Plane.Endpoint.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Endpoint.Block000

theorem actual_check : (LensEnvelope.Source.check) (entry 0) = true := by
  native_decide

end DiskCovering.N25.Lower.B16.Plane.Endpoint.Block000
