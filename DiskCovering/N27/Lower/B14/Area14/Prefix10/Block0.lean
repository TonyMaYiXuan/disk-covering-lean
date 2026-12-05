module

public import DiskCovering.N27.Lower.B14.Area14.WordCoverage
meta import DiskCovering.N27.Lower.B14.Area14.WordCoverage

@[expose] public section

namespace DiskCovering.N27.Classification.Area14.Prefix10.Block0

set_option maxRecDepth 100000

theorem checked : ∀ b c : Fin 3, prefixCheck 10 0 b c = true := by
  native_decide

end DiskCovering.N27.Classification.Area14.Prefix10.Block0
