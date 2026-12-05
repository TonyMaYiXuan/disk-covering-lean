module

public import DiskCovering.N27.Lower.B14.Residual.B14TenSupportChecks.Block000
public import DiskCovering.N27.Lower.B14.Residual.B14TenSupportChecks.Block001

@[expose] public section

namespace DiskCovering.N27.Residual.B14TenSupportCensus
open DiskCovering.N27.Residual

/-- All original states are retained. The shared checker theorem derives
pointwise validity from the complete contiguous range of checked blocks. -/
theorem all_blocks : ∀ i : Fin 125, table.blockCheck i=true := by
  have hblocks : ∀ b : Fin 2,
      FiniteRangeCheck.check B14TenSupportChecks.gate (b.val*64) 64 = true := by
    intro b
    fin_cases b
    · exact B14TenSupportChecks.Block000.checked
    · exact B14TenSupportChecks.Block001.checked
  have hall := FiniteRangeCheck.all_of_blocks B14TenSupportChecks.gate 64 2
    (by decide) (by decide) hblocks
  intro i
  simpa only [B14TenSupportChecks.gate, Bool.and_eq_true] using hall i

end DiskCovering.N27.Residual.B14TenSupportCensus
