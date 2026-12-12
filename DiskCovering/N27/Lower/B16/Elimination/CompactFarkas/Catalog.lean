module

public import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N27.Lower.B16.Elimination.CompactFarkas.Part00
meta import DiskCovering.N27.Lower.B16.Elimination.CompactFarkas.Part00
public import DiskCovering.N27.Lower.B16.Elimination.CompactFarkas.Part01
meta import DiskCovering.N27.Lower.B16.Elimination.CompactFarkas.Part01

@[expose] public section

namespace DiskCovering.N27.Lower.B16.Elimination.CompactFarkas.Residual.CompactFarkasB16

def blocks : List {rows : List (DiskCovering.N27.Lower.Residual.ActualPathFarkas.Certificate 16) //
    rows.all (fun c : DiskCovering.N27.Lower.Residual.ActualPathFarkas.Certificate 16 => c.check) = true} := [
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
    ⟨Block017.rows, Block017.checked⟩]

def checkedTable : DiskCovering.Exact.Certificate.IndexedBlocks.Checked
    (fun c : DiskCovering.N27.Lower.Residual.ActualPathFarkas.Certificate 16 => c.check = true) :=
  DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists (fun c : DiskCovering.N27.Lower.Residual.ActualPathFarkas.Certificate 16 => c.check) blocks

theorem size_checked : checkedTable.val.size = 1106 := by
  rw [checkedTable, DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists_size]
  native_decide

def entries (i : Fin 1106) : DiskCovering.N27.Lower.Residual.ActualPathFarkas.Certificate 16 :=
  checkedTable.val.get (i.cast size_checked.symm)

theorem checked (i : Fin 1106) : (entries i).check = true :=
  checkedTable.property (i.cast size_checked.symm)

end DiskCovering.N27.Lower.B16.Elimination.CompactFarkas.Residual.CompactFarkasB16
