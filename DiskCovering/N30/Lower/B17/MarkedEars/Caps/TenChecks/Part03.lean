module

public import DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapCheck
meta import DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapCheck

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Caps.TenChecks.MarkedCapTen3

set_option maxHeartbeats 0 in
set_option maxRecDepth 350000 in
theorem shard : ∀ i : Fin 494, DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapFast.rowTenFast ⟨1482 + i.val, by omega⟩ = true := by native_decide

end DiskCovering.N30.Lower.B17.MarkedEars.Caps.TenChecks.MarkedCapTen3
