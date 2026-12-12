module

public import DiskCovering.N24.Lower.B16.PhaseCells
public import DiskCovering.N24.Lower.B16.PhaseGrid

@[expose] public section

namespace DiskCovering.N24.Lower.B16.PhaseGrids
def rows : List DiskCovering.N24.Lower.B16.PhaseAffine.Cell := PhaseCells.Block000.rows ++
    PhaseCells.Block001.rows ++
    PhaseCells.Block002.rows ++
    PhaseCells.Block003.rows ++
    PhaseCells.Block004.rows ++
    PhaseCells.Block005.rows ++
    PhaseCells.Block006.rows ++
    PhaseCells.Block007.rows ++
    PhaseCells.Block008.rows ++
    PhaseCells.Block009.rows ++
    PhaseCells.Block010.rows ++
    PhaseCells.Block011.rows ++
    PhaseCells.Block012.rows ++
    PhaseCells.Block013.rows ++
    PhaseCells.Block014.rows ++
    PhaseCells.Block015.rows ++
    PhaseCells.Block016.rows ++
    PhaseCells.Block017.rows ++
    PhaseCells.Block018.rows ++
    PhaseCells.Block019.rows ++
    PhaseCells.Block020.rows ++
    PhaseCells.Block021.rows ++
    PhaseCells.Block022.rows ++
    PhaseCells.Block023.rows ++
    PhaseCells.Block024.rows ++
    PhaseCells.Block025.rows ++
    PhaseCells.Block026.rows ++
    PhaseCells.Block027.rows ++
    PhaseCells.Block028.rows ++
    PhaseCells.Block029.rows ++
    PhaseCells.Block030.rows ++
    PhaseCells.Block031.rows ++
    PhaseCells.Block032.rows ++
    PhaseCells.Block033.rows ++
    PhaseCells.Block034.rows ++
    PhaseCells.Block035.rows ++
    PhaseCells.Block036.rows ++
    PhaseCells.Block037.rows ++
    PhaseCells.Block038.rows ++
    PhaseCells.Block039.rows ++
    []
theorem all_accepted : rows.all DiskCovering.N24.Lower.B16.PhaseAffine.check=true := by
  simp only [rows,List.all_append,List.all_nil,PhaseCells.Block000.accepted,
    PhaseCells.Block001.accepted,
    PhaseCells.Block002.accepted,
    PhaseCells.Block003.accepted,
    PhaseCells.Block004.accepted,
    PhaseCells.Block005.accepted,
    PhaseCells.Block006.accepted,
    PhaseCells.Block007.accepted,
    PhaseCells.Block008.accepted,
    PhaseCells.Block009.accepted,
    PhaseCells.Block010.accepted,
    PhaseCells.Block011.accepted,
    PhaseCells.Block012.accepted,
    PhaseCells.Block013.accepted,
    PhaseCells.Block014.accepted,
    PhaseCells.Block015.accepted,
    PhaseCells.Block016.accepted,
    PhaseCells.Block017.accepted,
    PhaseCells.Block018.accepted,
    PhaseCells.Block019.accepted,
    PhaseCells.Block020.accepted,
    PhaseCells.Block021.accepted,
    PhaseCells.Block022.accepted,
    PhaseCells.Block023.accepted,
    PhaseCells.Block024.accepted,
    PhaseCells.Block025.accepted,
    PhaseCells.Block026.accepted,
    PhaseCells.Block027.accepted,
    PhaseCells.Block028.accepted,
    PhaseCells.Block029.accepted,
    PhaseCells.Block030.accepted,
    PhaseCells.Block031.accepted,
    PhaseCells.Block032.accepted,
    PhaseCells.Block033.accepted,
    PhaseCells.Block034.accepted,
    PhaseCells.Block035.accepted,
    PhaseCells.Block036.accepted,
    PhaseCells.Block037.accepted,
    PhaseCells.Block038.accepted,
    PhaseCells.Block039.accepted,Bool.true_and]
end DiskCovering.N24.Lower.B16.PhaseGrids
