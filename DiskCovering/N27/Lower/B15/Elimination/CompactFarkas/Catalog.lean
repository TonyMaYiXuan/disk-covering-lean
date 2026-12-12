module

public import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N27.Lower.B15.Elimination.CompactFarkas.Part00
meta import DiskCovering.N27.Lower.B15.Elimination.CompactFarkas.Part00
public import DiskCovering.N27.Lower.B15.Elimination.CompactFarkas.Part01
meta import DiskCovering.N27.Lower.B15.Elimination.CompactFarkas.Part01

@[expose] public section

namespace DiskCovering.N27.Lower.B15.Elimination.CompactFarkas.Residual.CompactFarkasB15

def blocks : List {rows : List (DiskCovering.N27.Lower.Residual.ActualPathFarkas.Certificate 15) //
    rows.all (fun c : DiskCovering.N27.Lower.Residual.ActualPathFarkas.Certificate 15 => c.check) = true} := [
    ⟨Block000.rows, Block000.checked⟩,
    ⟨Block001.rows, Block001.checked⟩,
    ⟨Block002.rows, Block002.checked⟩,
    ⟨Block003.rows, Block003.checked⟩,
    ⟨Block004.rows, Block004.checked⟩,
    ⟨Block005.rows, Block005.checked⟩,
    ⟨Block006.rows, Block006.checked⟩,
    ⟨Block007.rows, Block007.checked⟩,
    ⟨Block008.rows, Block008.checked⟩,
    ⟨Block009.rows, Block009.checked⟩,
    ⟨Block010.rows, Block010.checked⟩,
    ⟨Block011.rows, Block011.checked⟩,
    ⟨Block012.rows, Block012.checked⟩,
    ⟨Block013.rows, Block013.checked⟩,
    ⟨Block014.rows, Block014.checked⟩,
    ⟨Block015.rows, Block015.checked⟩,
    ⟨Block016.rows, Block016.checked⟩,
    ⟨Block017.rows, Block017.checked⟩,
    ⟨Block018.rows, Block018.checked⟩,
    ⟨Block019.rows, Block019.checked⟩,
    ⟨Block020.rows, Block020.checked⟩,
    ⟨Block021.rows, Block021.checked⟩,
    ⟨Block022.rows, Block022.checked⟩,
    ⟨Block023.rows, Block023.checked⟩,
    ⟨Block024.rows, Block024.checked⟩,
    ⟨Block025.rows, Block025.checked⟩,
    ⟨Block026.rows, Block026.checked⟩,
    ⟨Block027.rows, Block027.checked⟩,
    ⟨Block028.rows, Block028.checked⟩,
    ⟨Block029.rows, Block029.checked⟩,
    ⟨Block030.rows, Block030.checked⟩,
    ⟨Block031.rows, Block031.checked⟩,
    ⟨Block032.rows, Block032.checked⟩,
    ⟨Block033.rows, Block033.checked⟩,
    ⟨Block034.rows, Block034.checked⟩,
    ⟨Block035.rows, Block035.checked⟩,
    ⟨Block036.rows, Block036.checked⟩,
    ⟨Block037.rows, Block037.checked⟩,
    ⟨Block038.rows, Block038.checked⟩,
    ⟨Block039.rows, Block039.checked⟩]

def checkedTable : DiskCovering.Exact.Certificate.IndexedBlocks.Checked
    (fun c : DiskCovering.N27.Lower.Residual.ActualPathFarkas.Certificate 15 => c.check = true) :=
  DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists (fun c : DiskCovering.N27.Lower.Residual.ActualPathFarkas.Certificate 15 => c.check) blocks

theorem size_checked : checkedTable.val.size = 2549 := by
  rw [checkedTable, DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists_size]
  native_decide

def entries (i : Fin 2549) : DiskCovering.N27.Lower.Residual.ActualPathFarkas.Certificate 15 :=
  checkedTable.val.get (i.cast size_checked.symm)

theorem checked (i : Fin 2549) : (entries i).check = true :=
  checkedTable.property (i.cast size_checked.symm)

end DiskCovering.N27.Lower.B15.Elimination.CompactFarkas.Residual.CompactFarkasB15
