module

public import DiskCovering.N27.Lower.B15.Classification.B15TenSourceChecks.Block000
public import DiskCovering.N27.Lower.B15.Classification.B15TenSourceChecks.Block001
public import DiskCovering.N27.Lower.B15.Classification.B15TenSourceChecks.Block002
public import DiskCovering.N27.Lower.B15.Classification.B15TenSourceChecks.Block003

@[expose] public section

namespace DiskCovering.N27.Classification.B15TenLayerData
open DiskCovering.N27.Residual

/-- All original states are retained. The shared checker theorem derives
pointwise validity from the complete contiguous range of checked blocks. -/
theorem sources_checked : ∀ i, (table.source i).check table.paths=true := by
  have hblocks : ∀ b : Fin 4,
      FiniteRangeCheck.check B15TenSourceChecks.gate (b.val*4096) 4096 = true := by
    intro b
    fin_cases b
    · exact B15TenSourceChecks.Block000.checked
    · exact B15TenSourceChecks.Block001.checked
    · exact B15TenSourceChecks.Block002.checked
    · exact B15TenSourceChecks.Block003.checked
  have hall := FiniteRangeCheck.all_of_blocks B15TenSourceChecks.gate 4096 4
    (by decide) (by decide) hblocks
  intro i
  simpa only [B15TenSourceChecks.gate, Bool.and_eq_true] using hall i

end DiskCovering.N27.Classification.B15TenLayerData
