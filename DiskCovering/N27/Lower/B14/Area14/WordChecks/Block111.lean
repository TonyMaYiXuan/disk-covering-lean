module

public import DiskCovering.N27.Lower.B14.Area14.TransportSound
meta import DiskCovering.N27.Lower.B14.Area14.TransportSound
public import DiskCovering.N27.Lower.B14.Area14.WordData.Block111
meta import DiskCovering.N27.Lower.B14.Area14.WordData.Block111

@[expose] public section

namespace DiskCovering.N27.Classification.Area14.WordChecks.Block111

set_option maxRecDepth 100000

theorem accepted : WordData.Block111.rows.all mapGood = true := by native_decide

def block : WordBlock := wordBlock WordData.Block111.rows accepted

end DiskCovering.N27.Classification.Area14.WordChecks.Block111
