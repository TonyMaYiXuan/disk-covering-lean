module

public import DiskCovering.N27.Lower.B14.Area14.TransportSound
meta import DiskCovering.N27.Lower.B14.Area14.TransportSound
public import DiskCovering.N27.Lower.B14.Area14.WordData.Block129
meta import DiskCovering.N27.Lower.B14.Area14.WordData.Block129

@[expose] public section

namespace DiskCovering.N27.Classification.Area14.WordChecks.Block129

set_option maxRecDepth 100000

theorem accepted : WordData.Block129.rows.all mapGood = true := by native_decide

def block : WordBlock := wordBlock WordData.Block129.rows accepted

end DiskCovering.N27.Classification.Area14.WordChecks.Block129
