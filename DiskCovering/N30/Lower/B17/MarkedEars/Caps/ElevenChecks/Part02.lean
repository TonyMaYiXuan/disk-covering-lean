module

public import DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapCheck
meta import DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapCheck

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Caps.ElevenChecks.MarkedCapEleven2

set_option maxHeartbeats 0 in
set_option maxRecDepth 350000 in
theorem shard : ∀ i : Fin 166, DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapFast.rowElevenFast ⟨332 + i.val, by omega⟩ = true := by native_decide

end DiskCovering.N30.Lower.B17.MarkedEars.Caps.ElevenChecks.MarkedCapEleven2
