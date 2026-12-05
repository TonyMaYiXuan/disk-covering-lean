module

public import DiskCovering.N25.Lower.B16.LensEnvelope.Model
public import DiskCovering.N25.Lower.B16.LensEnvelope.Data
meta import DiskCovering.N25.Lower.B16.LensEnvelope.Data

@[expose] public section

namespace DiskCovering.N25.B16.LensEnvelope.Block004

theorem actual_check : (Source.check) (entry 4) = true := by
  native_decide

end DiskCovering.N25.B16.LensEnvelope.Block004
