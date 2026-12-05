module

public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block000
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block001
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block002
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block003
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block004
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block005
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block006
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block007
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block008
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block009
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block010
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block011
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block012
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block013
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block014
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block015
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block016
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block017
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block018
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block019
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block020
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block021
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block022
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block023
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block024
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block025
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block026
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block027
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block028
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block029
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block030
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block031
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block032
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block033
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block034
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block035
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block036
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block037
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block038
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block039
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block040
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block041
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block042
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block043
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block044
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block045
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block046
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block047
public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks.Block048

@[expose] public section

namespace DiskCovering.N27.Residual.B15SupportCensus

theorem all_blocks : ∀ i : Fin 49,table.blockCheck i=true := by
  intro i
  fin_cases i
  · exact B15SupportChecks.Block000.checked
  · exact B15SupportChecks.Block001.checked
  · exact B15SupportChecks.Block002.checked
  · exact B15SupportChecks.Block003.checked
  · exact B15SupportChecks.Block004.checked
  · exact B15SupportChecks.Block005.checked
  · exact B15SupportChecks.Block006.checked
  · exact B15SupportChecks.Block007.checked
  · exact B15SupportChecks.Block008.checked
  · exact B15SupportChecks.Block009.checked
  · exact B15SupportChecks.Block010.checked
  · exact B15SupportChecks.Block011.checked
  · exact B15SupportChecks.Block012.checked
  · exact B15SupportChecks.Block013.checked
  · exact B15SupportChecks.Block014.checked
  · exact B15SupportChecks.Block015.checked
  · exact B15SupportChecks.Block016.checked
  · exact B15SupportChecks.Block017.checked
  · exact B15SupportChecks.Block018.checked
  · exact B15SupportChecks.Block019.checked
  · exact B15SupportChecks.Block020.checked
  · exact B15SupportChecks.Block021.checked
  · exact B15SupportChecks.Block022.checked
  · exact B15SupportChecks.Block023.checked
  · exact B15SupportChecks.Block024.checked
  · exact B15SupportChecks.Block025.checked
  · exact B15SupportChecks.Block026.checked
  · exact B15SupportChecks.Block027.checked
  · exact B15SupportChecks.Block028.checked
  · exact B15SupportChecks.Block029.checked
  · exact B15SupportChecks.Block030.checked
  · exact B15SupportChecks.Block031.checked
  · exact B15SupportChecks.Block032.checked
  · exact B15SupportChecks.Block033.checked
  · exact B15SupportChecks.Block034.checked
  · exact B15SupportChecks.Block035.checked
  · exact B15SupportChecks.Block036.checked
  · exact B15SupportChecks.Block037.checked
  · exact B15SupportChecks.Block038.checked
  · exact B15SupportChecks.Block039.checked
  · exact B15SupportChecks.Block040.checked
  · exact B15SupportChecks.Block041.checked
  · exact B15SupportChecks.Block042.checked
  · exact B15SupportChecks.Block043.checked
  · exact B15SupportChecks.Block044.checked
  · exact B15SupportChecks.Block045.checked
  · exact B15SupportChecks.Block046.checked
  · exact B15SupportChecks.Block047.checked
  · exact B15SupportChecks.Block048.checked

end DiskCovering.N27.Residual.B15SupportCensus
