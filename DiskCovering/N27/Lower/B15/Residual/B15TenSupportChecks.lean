module

public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block000
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block001
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block002
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block003
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block004
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block005
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block006
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block007
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block008
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block009
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block010
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block011
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block012
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block013
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block014
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block015
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block016
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block017
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block018
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block019
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block020
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block021
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block022
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block023
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block024
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block025
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block026
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block027
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block028
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block029
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block030
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block031
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block032
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block033
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block034
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block035
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block036
public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks.Block037

@[expose] public section

namespace DiskCovering.N27.Residual.B15TenSupportCensus
open DiskCovering.N27.Residual

/-- All original states are retained. The shared checker theorem derives
pointwise validity from the complete contiguous range of checked blocks. -/
theorem all_blocks : ∀ i : Fin 2401, table.blockCheck i=true := by
  have hblocks : ∀ b : Fin 38,
      FiniteRangeCheck.check B15TenSupportChecks.gate (b.val*64) 64 = true := by
    intro b
    fin_cases b
    · exact B15TenSupportChecks.Block000.checked
    · exact B15TenSupportChecks.Block001.checked
    · exact B15TenSupportChecks.Block002.checked
    · exact B15TenSupportChecks.Block003.checked
    · exact B15TenSupportChecks.Block004.checked
    · exact B15TenSupportChecks.Block005.checked
    · exact B15TenSupportChecks.Block006.checked
    · exact B15TenSupportChecks.Block007.checked
    · exact B15TenSupportChecks.Block008.checked
    · exact B15TenSupportChecks.Block009.checked
    · exact B15TenSupportChecks.Block010.checked
    · exact B15TenSupportChecks.Block011.checked
    · exact B15TenSupportChecks.Block012.checked
    · exact B15TenSupportChecks.Block013.checked
    · exact B15TenSupportChecks.Block014.checked
    · exact B15TenSupportChecks.Block015.checked
    · exact B15TenSupportChecks.Block016.checked
    · exact B15TenSupportChecks.Block017.checked
    · exact B15TenSupportChecks.Block018.checked
    · exact B15TenSupportChecks.Block019.checked
    · exact B15TenSupportChecks.Block020.checked
    · exact B15TenSupportChecks.Block021.checked
    · exact B15TenSupportChecks.Block022.checked
    · exact B15TenSupportChecks.Block023.checked
    · exact B15TenSupportChecks.Block024.checked
    · exact B15TenSupportChecks.Block025.checked
    · exact B15TenSupportChecks.Block026.checked
    · exact B15TenSupportChecks.Block027.checked
    · exact B15TenSupportChecks.Block028.checked
    · exact B15TenSupportChecks.Block029.checked
    · exact B15TenSupportChecks.Block030.checked
    · exact B15TenSupportChecks.Block031.checked
    · exact B15TenSupportChecks.Block032.checked
    · exact B15TenSupportChecks.Block033.checked
    · exact B15TenSupportChecks.Block034.checked
    · exact B15TenSupportChecks.Block035.checked
    · exact B15TenSupportChecks.Block036.checked
    · exact B15TenSupportChecks.Block037.checked
  have hall := FiniteRangeCheck.all_of_blocks B15TenSupportChecks.gate 64 38
    (by decide) (by decide) hblocks
  intro i
  simpa only [B15TenSupportChecks.gate, Bool.and_eq_true] using hall i

end DiskCovering.N27.Residual.B15TenSupportCensus
