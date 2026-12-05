module

public import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block000
meta import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block000
public import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block001
meta import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block001
public import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block002
meta import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block002
public import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block003
meta import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block003
public import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block004
meta import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block004
public import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block005
meta import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block005
public import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block006
meta import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block006
public import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block007
meta import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block007
public import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block008
meta import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block008
public import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block009
meta import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block009
public import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block010
meta import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block010
public import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block011
meta import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block011
public import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block012
meta import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block012
public import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block013
meta import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block013
public import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block014
meta import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block014
public import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block015
meta import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block015
public import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block016
meta import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block016
public import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block017
meta import DiskCovering.N27.Lower.B16.Residual.CompactFarkas.Block017

@[expose] public section

namespace DiskCovering.N27.Residual.CompactFarkasB16

def blocks : List {rows : List (ActualPathFarkas.Certificate 16) //
    rows.all (fun c : ActualPathFarkas.Certificate 16 => c.check) = true} := [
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

def checkedTable : IndexedBlocks.Checked
    (fun c : ActualPathFarkas.Certificate 16 => c.check = true) :=
  IndexedBlocks.ofCheckedLists (fun c : ActualPathFarkas.Certificate 16 => c.check) blocks

theorem size_checked : checkedTable.val.size = 1106 := by
  rw [checkedTable, IndexedBlocks.ofCheckedLists_size]
  native_decide

def entries (i : Fin 1106) : ActualPathFarkas.Certificate 16 :=
  checkedTable.val.get (i.cast size_checked.symm)

theorem checked (i : Fin 1106) : (entries i).check = true :=
  checkedTable.property (i.cast size_checked.symm)

end DiskCovering.N27.Residual.CompactFarkasB16
