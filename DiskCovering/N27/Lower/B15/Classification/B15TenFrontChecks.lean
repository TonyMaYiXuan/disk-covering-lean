module

public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block000
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block001
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block002
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block003
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block004
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block005
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block006
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block007
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block008
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block009
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block010
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block011
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block012
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block013
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block014
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block015
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block016
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block017
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block018
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block019
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block020
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block021
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block022
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block023
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block024
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block025
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block026
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block027
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block028
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block029
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block030
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block031
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block032
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block033
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block034
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block035
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block036
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block037
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block038
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block039
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block040
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block041
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block042
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block043
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block044
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block045
public import DiskCovering.N27.Lower.B15.Classification.B15TenFrontChecks.Block046

@[expose] public section

namespace DiskCovering.N27.Classification.B15TenLayerData
open DiskCovering.N27.Residual

/-- All original states are retained. The shared checker theorem derives
pointwise validity from the complete contiguous range of checked blocks. -/
theorem all_front : ∀ w : Fin 2967, B15TenAnnulus.formatBlock w=true ∧ table.frontCheck w=true := by
  have hblocks : ∀ b : Fin 47,
      FiniteRangeCheck.check B15TenFrontChecks.gate (b.val*64) 64 = true := by
    intro b
    fin_cases b
    · exact B15TenFrontChecks.Block000.checked
    · exact B15TenFrontChecks.Block001.checked
    · exact B15TenFrontChecks.Block002.checked
    · exact B15TenFrontChecks.Block003.checked
    · exact B15TenFrontChecks.Block004.checked
    · exact B15TenFrontChecks.Block005.checked
    · exact B15TenFrontChecks.Block006.checked
    · exact B15TenFrontChecks.Block007.checked
    · exact B15TenFrontChecks.Block008.checked
    · exact B15TenFrontChecks.Block009.checked
    · exact B15TenFrontChecks.Block010.checked
    · exact B15TenFrontChecks.Block011.checked
    · exact B15TenFrontChecks.Block012.checked
    · exact B15TenFrontChecks.Block013.checked
    · exact B15TenFrontChecks.Block014.checked
    · exact B15TenFrontChecks.Block015.checked
    · exact B15TenFrontChecks.Block016.checked
    · exact B15TenFrontChecks.Block017.checked
    · exact B15TenFrontChecks.Block018.checked
    · exact B15TenFrontChecks.Block019.checked
    · exact B15TenFrontChecks.Block020.checked
    · exact B15TenFrontChecks.Block021.checked
    · exact B15TenFrontChecks.Block022.checked
    · exact B15TenFrontChecks.Block023.checked
    · exact B15TenFrontChecks.Block024.checked
    · exact B15TenFrontChecks.Block025.checked
    · exact B15TenFrontChecks.Block026.checked
    · exact B15TenFrontChecks.Block027.checked
    · exact B15TenFrontChecks.Block028.checked
    · exact B15TenFrontChecks.Block029.checked
    · exact B15TenFrontChecks.Block030.checked
    · exact B15TenFrontChecks.Block031.checked
    · exact B15TenFrontChecks.Block032.checked
    · exact B15TenFrontChecks.Block033.checked
    · exact B15TenFrontChecks.Block034.checked
    · exact B15TenFrontChecks.Block035.checked
    · exact B15TenFrontChecks.Block036.checked
    · exact B15TenFrontChecks.Block037.checked
    · exact B15TenFrontChecks.Block038.checked
    · exact B15TenFrontChecks.Block039.checked
    · exact B15TenFrontChecks.Block040.checked
    · exact B15TenFrontChecks.Block041.checked
    · exact B15TenFrontChecks.Block042.checked
    · exact B15TenFrontChecks.Block043.checked
    · exact B15TenFrontChecks.Block044.checked
    · exact B15TenFrontChecks.Block045.checked
    · exact B15TenFrontChecks.Block046.checked
  have hall := FiniteRangeCheck.all_of_blocks B15TenFrontChecks.gate 64 47
    (by decide) (by decide) hblocks
  intro i
  simpa only [B15TenFrontChecks.gate, Bool.and_eq_true] using hall i

end DiskCovering.N27.Classification.B15TenLayerData
