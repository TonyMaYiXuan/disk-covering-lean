module

public import DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Part00
public import DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Part01
public import DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Part02
public import DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Part03
public import DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Part04

@[expose] public section

namespace DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenSupportCensus
open DiskCovering.N27.Lower.Residual

/-- All original states are retained. The shared checker theorem derives
pointwise validity from the complete contiguous range of checked blocks. -/
theorem all_blocks : ∀ i : Fin 2401, table.blockCheck i=true := by
  have hblocks : ∀ b : Fin 38,
      DiskCovering.Exact.Certificate.FiniteRangeCheck.check TenSupportChecks.Residual.B15TenSupportChecks.gate (b.val*64) 64 = true := by
    intro b
    fin_cases b
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block000.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block001.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block002.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block003.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block004.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block005.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block006.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block007.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block008.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block009.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block010.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block011.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block012.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block013.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block014.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block015.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block016.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block017.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block018.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block019.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block020.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block021.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block022.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block023.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block024.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block025.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block026.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block027.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block028.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block029.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block030.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block031.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block032.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block033.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block034.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block035.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block036.checked
    · exact TenSupportChecks.Residual.B15TenSupportChecks.Block037.checked
  have hall := DiskCovering.Exact.Certificate.FiniteRangeCheck.all_of_blocks TenSupportChecks.Residual.B15TenSupportChecks.gate 64 38
    (by decide) (by decide) hblocks
  intro i
  simpa only [TenSupportChecks.Residual.B15TenSupportChecks.gate, Bool.and_eq_true] using hall i

end DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenSupportCensus
