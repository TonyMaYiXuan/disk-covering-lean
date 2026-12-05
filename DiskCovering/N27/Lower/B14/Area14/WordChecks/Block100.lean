module

public import DiskCovering.N27.Lower.B14.Area14.TransportSound
meta import DiskCovering.N27.Lower.B14.Area14.TransportSound
public import DiskCovering.N27.Lower.B14.Area14.WordData.Block100
meta import DiskCovering.N27.Lower.B14.Area14.WordData.Block100

@[expose] public section

namespace DiskCovering.N27.Classification.Area14.WordChecks.Block100

set_option maxRecDepth 100000

theorem accepted : WordData.Block100.rows.all mapGood = true := by native_decide

def block : WordBlock := wordBlock WordData.Block100.rows accepted

end DiskCovering.N27.Classification.Area14.WordChecks.Block100
