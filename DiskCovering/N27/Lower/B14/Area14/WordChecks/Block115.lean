module

public import DiskCovering.N27.Lower.B14.Area14.TransportSound
meta import DiskCovering.N27.Lower.B14.Area14.TransportSound
public import DiskCovering.N27.Lower.B14.Area14.WordData.Block115
meta import DiskCovering.N27.Lower.B14.Area14.WordData.Block115

@[expose] public section

namespace DiskCovering.N27.Classification.Area14.WordChecks.Block115

set_option maxRecDepth 100000

theorem accepted : WordData.Block115.rows.all mapGood = true := by native_decide

def block : WordBlock := wordBlock WordData.Block115.rows accepted

end DiskCovering.N27.Classification.Area14.WordChecks.Block115
