module

public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts.Block000
public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts.Block001
public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts.Block002
public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts.Block003
public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts.Block004
public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts.Block005
public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts.Block006
public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts.Block007
public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts.Block008
public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts.Block009
public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts.Block010
public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts.Block011
public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts.Block012
public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts.Block013
public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts.Block014
public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts.Block015
public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts.Block016
public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts.Block017
public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts.Block018
public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts.Block019

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts

def chartKey : Fin 78→Box := (fun _vidx : Fin 78 => (#[⟨0,15⟩,⟨0,23⟩,⟨0,27⟩,⟨0,29⟩,⟨0,30⟩,⟨0,31⟩,⟨0,39⟩,⟨0,43⟩,⟨0,45⟩,⟨0,47⟩,⟨0,51⟩,⟨0,55⟩,⟨0,63⟩,⟨0,75⟩,⟨0,77⟩,⟨0,78⟩,⟨0,79⟩,⟨0,83⟩,⟨0,85⟩,⟨0,86⟩,⟨0,87⟩,⟨0,90⟩,⟨0,91⟩,⟨0,92⟩,⟨0,93⟩,⟨0,94⟩,⟨0,95⟩,⟨0,99⟩,⟨0,101⟩,⟨0,103⟩,⟨0,106⟩,⟨0,107⟩,⟨0,108⟩,⟨0,109⟩,⟨0,110⟩,⟨0,111⟩,⟨0,114⟩,⟨0,115⟩,⟨0,117⟩,⟨0,118⟩,⟨0,119⟩,⟨0,122⟩,⟨0,123⟩,⟨0,124⟩,⟨0,125⟩,⟨0,126⟩,⟨0,127⟩,⟨0,147⟩,⟨0,149⟩,⟨0,151⟩,⟨0,155⟩,⟨0,157⟩,⟨0,158⟩,⟨0,159⟩,⟨0,171⟩,⟨0,173⟩,⟨0,175⟩,⟨0,179⟩,⟨0,183⟩,⟨0,191⟩,⟨0,219⟩,⟨0,221⟩,⟨0,222⟩,⟨0,223⟩,⟨0,237⟩,⟨0,238⟩,⟨0,239⟩,⟨0,245⟩,⟨0,247⟩,⟨0,253⟩,⟨0,254⟩,⟨0,255⟩,⟨0,365⟩,⟨0,367⟩,⟨0,383⟩,⟨0,511⟩,⟨1,0⟩,⟨3,0⟩]).getD _vidx.val ⟨0, 0⟩)
def chartList : Fin 78→Chart := (fun _vidx : Fin 78 => (#[Block000.row 0,Block000.row 1,Block000.row 2,Block000.row 3,Block001.row 0,Block001.row 1,Block001.row 2,Block001.row 3,Block002.row 0,Block002.row 1,Block002.row 2,Block002.row 3,Block003.row 0,Block003.row 1,Block003.row 2,Block003.row 3,Block004.row 0,Block004.row 1,Block004.row 2,Block004.row 3,Block005.row 0,Block005.row 1,Block005.row 2,Block005.row 3,Block006.row 0,Block006.row 1,Block006.row 2,Block006.row 3,Block007.row 0,Block007.row 1,Block007.row 2,Block007.row 3,Block008.row 0,Block008.row 1,Block008.row 2,Block008.row 3,Block009.row 0,Block009.row 1,Block009.row 2,Block009.row 3,Block010.row 0,Block010.row 1,Block010.row 2,Block010.row 3,Block011.row 0,Block011.row 1,Block011.row 2,Block011.row 3,Block012.row 0,Block012.row 1,Block012.row 2,Block012.row 3,Block013.row 0,Block013.row 1,Block013.row 2,Block013.row 3,Block014.row 0,Block014.row 1,Block014.row 2,Block014.row 3,Block015.row 0,Block015.row 1,Block015.row 2,Block015.row 3,Block016.row 0,Block016.row 1,Block016.row 2,Block016.row 3,Block017.row 0,Block017.row 1,Block017.row 2,Block017.row 3,Block018.row 0,Block018.row 1,Block018.row 2,Block018.row 3,Block019.row 0,Block019.row 1]).getD _vidx.val (Block000.row 0))
set_option maxRecDepth 4096 in
theorem charts_checked (i : Fin 78) :
    (chartList i).box=chartKey i ∧ Geometry (chartKey i) ∧ AngularValid (chartList i) ∧ PriceValid (chartList i) := by
  fin_cases i <;> refine ⟨rfl,?_⟩
  · exact Block000.checked 0
  · exact Block000.checked 1
  · exact Block000.checked 2
  · exact Block000.checked 3
  · exact Block001.checked 0
  · exact Block001.checked 1
  · exact Block001.checked 2
  · exact Block001.checked 3
  · exact Block002.checked 0
  · exact Block002.checked 1
  · exact Block002.checked 2
  · exact Block002.checked 3
  · exact Block003.checked 0
  · exact Block003.checked 1
  · exact Block003.checked 2
  · exact Block003.checked 3
  · exact Block004.checked 0
  · exact Block004.checked 1
  · exact Block004.checked 2
  · exact Block004.checked 3
  · exact Block005.checked 0
  · exact Block005.checked 1
  · exact Block005.checked 2
  · exact Block005.checked 3
  · exact Block006.checked 0
  · exact Block006.checked 1
  · exact Block006.checked 2
  · exact Block006.checked 3
  · exact Block007.checked 0
  · exact Block007.checked 1
  · exact Block007.checked 2
  · exact Block007.checked 3
  · exact Block008.checked 0
  · exact Block008.checked 1
  · exact Block008.checked 2
  · exact Block008.checked 3
  · exact Block009.checked 0
  · exact Block009.checked 1
  · exact Block009.checked 2
  · exact Block009.checked 3
  · exact Block010.checked 0
  · exact Block010.checked 1
  · exact Block010.checked 2
  · exact Block010.checked 3
  · exact Block011.checked 0
  · exact Block011.checked 1
  · exact Block011.checked 2
  · exact Block011.checked 3
  · exact Block012.checked 0
  · exact Block012.checked 1
  · exact Block012.checked 2
  · exact Block012.checked 3
  · exact Block013.checked 0
  · exact Block013.checked 1
  · exact Block013.checked 2
  · exact Block013.checked 3
  · exact Block014.checked 0
  · exact Block014.checked 1
  · exact Block014.checked 2
  · exact Block014.checked 3
  · exact Block015.checked 0
  · exact Block015.checked 1
  · exact Block015.checked 2
  · exact Block015.checked 3
  · exact Block016.checked 0
  · exact Block016.checked 1
  · exact Block016.checked 2
  · exact Block016.checked 3
  · exact Block017.checked 0
  · exact Block017.checked 1
  · exact Block017.checked 2
  · exact Block017.checked 3
  · exact Block018.checked 0
  · exact Block018.checked 1
  · exact Block018.checked 2
  · exact Block018.checked 3
  · exact Block019.checked 0
  · exact Block019.checked 1

end DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts
