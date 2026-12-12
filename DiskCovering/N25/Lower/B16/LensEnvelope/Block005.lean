module

public import DiskCovering.N25.Lower.B16.LensEnvelope.Model
public import DiskCovering.N25.Lower.B16.LensEnvelope.Data
meta import DiskCovering.N25.Lower.B16.LensEnvelope.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B16.LensEnvelope.Block005

theorem actual_check : (DiskCovering.N25.Lower.B16.LensEnvelope.Source.check) (entry 5) = true := by
  native_decide

end DiskCovering.N25.Lower.B16.LensEnvelope.Block005
