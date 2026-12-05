module

public import DiskCovering.N27.Lower.B14.Area14.WordCoverage
meta import DiskCovering.N27.Lower.B14.Area14.WordCoverage

@[expose] public section

namespace DiskCovering.N27.Classification.Area14.Prefix11.Block2

set_option maxRecDepth 100000

theorem checked : ∀ b c : Fin 3, prefixCheck 11 2 b c = true := by
  native_decide

end DiskCovering.N27.Classification.Area14.Prefix11.Block2
