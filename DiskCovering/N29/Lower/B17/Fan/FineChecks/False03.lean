module

public import DiskCovering.N29.Lower.B17.Fan.FineSlice
meta import DiskCovering.N29.Lower.B17.Fan.FineSlice

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Fan.FineChecks.B17Unit22.FanFine.False3
open DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine (ordMatrix rowCheckFast)
open DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct

theorem ok : ∀ k : Fin 32, rowCheckFast ordMatrix false ⟨96 + k.val, by omega⟩ = true := by native_decide

end DiskCovering.N29.Lower.B17.Fan.FineChecks.B17Unit22.FanFine.False3
