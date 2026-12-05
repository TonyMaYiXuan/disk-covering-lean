module

public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block000
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block001
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block002
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block003
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block004
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block005
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block006
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block007
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block008
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block009
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block010
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block011
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block012
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block013
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block014
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block015
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block016
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block017
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block018
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block019
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block020
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block021
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block022
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block023
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block024
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block025
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block026
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionData.Block027

@[expose] public section

/-! The original 217 closed leaves, with the fan and zigzag row in that order. -/
namespace DiskCovering.N19.Hexagon.HalfSelectionData
open HalfSelection

def checkedTable : IndexedBlocks.Checked (fun c : Case => c.check = true) :=
  IndexedBlocks.ofCheckedLists Case.check [
    ⟨Block000.actual, Block000.actual_check⟩,
    ⟨Block001.actual, Block001.actual_check⟩,
    ⟨Block002.actual, Block002.actual_check⟩,
    ⟨Block003.actual, Block003.actual_check⟩,
    ⟨Block004.actual, Block004.actual_check⟩,
    ⟨Block005.actual, Block005.actual_check⟩,
    ⟨Block006.actual, Block006.actual_check⟩,
    ⟨Block007.actual, Block007.actual_check⟩,
    ⟨Block008.actual, Block008.actual_check⟩,
    ⟨Block009.actual, Block009.actual_check⟩,
    ⟨Block010.actual, Block010.actual_check⟩,
    ⟨Block011.actual, Block011.actual_check⟩,
    ⟨Block012.actual, Block012.actual_check⟩,
    ⟨Block013.actual, Block013.actual_check⟩,
    ⟨Block014.actual, Block014.actual_check⟩,
    ⟨Block015.actual, Block015.actual_check⟩,
    ⟨Block016.actual, Block016.actual_check⟩,
    ⟨Block017.actual, Block017.actual_check⟩,
    ⟨Block018.actual, Block018.actual_check⟩,
    ⟨Block019.actual, Block019.actual_check⟩,
    ⟨Block020.actual, Block020.actual_check⟩,
    ⟨Block021.actual, Block021.actual_check⟩,
    ⟨Block022.actual, Block022.actual_check⟩,
    ⟨Block023.actual, Block023.actual_check⟩,
    ⟨Block024.actual, Block024.actual_check⟩,
    ⟨Block025.actual, Block025.actual_check⟩,
    ⟨Block026.actual, Block026.actual_check⟩,
    ⟨Block027.actual, Block027.actual_check⟩
  ]

theorem source_count : checkedTable.val.size = 434 := by
  rw [checkedTable, IndexedBlocks.ofCheckedLists_size]
  decide +kernel

def row (i : Fin 434) : Case :=
  checkedTable.val.get (i.cast source_count.symm)

theorem row_checked (i : Fin 434) : (row i).check = true :=
  checkedTable.property _

def checkRows {n : ℕ} (rows : Fin n → Case) : Bool :=
  decide (∀ i, (rows i).check = true)

theorem checkRows_sound {n : ℕ} {rows : Fin n → Case}
    (h : checkRows rows = true) : ∀ i, (rows i).check = true := by
  unfold checkRows at h
  exact of_decide_eq_true h

private theorem checkRows_complete {n : ℕ} {rows : Fin n → Case}
    (h : ∀ i, (rows i).check = true) : checkRows rows = true := by
  unfold checkRows
  exact decide_eq_true h

theorem actual_check : checkRows row = true := checkRows_complete (rows := row) row_checked

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- The key check projects only the leaf and pairing columns. -/
theorem row_keys (i : Fin 434) :
    (row i).leaf.val = i.val / 2 ∧ (row i).other.val = i.val % 2 + 1 := by
  have allKeys : ∀ j : Fin 434,
      (row j).leaf.val = j.val / 2 ∧ (row j).other.val = j.val % 2 + 1 := by
    decide +kernel
  exact allKeys i

def index (leaf : Fin 217) (other : Fin 3) (ho : other = 1 ∨ other = 2) : Fin 434 :=
  ⟨2 * leaf.val + (other.val - 1), by
    have hl := leaf.isLt
    rcases ho with rfl | rfl <;> omega⟩

theorem lookup_keys (leaf : Fin 217) (other : Fin 3) (ho : other = 1 ∨ other = 2) :
    (row (index leaf other ho)).leaf = leaf ∧ (row (index leaf other ho)).other = other := by
  obtain ⟨hl, hr⟩ := row_keys (index leaf other ho)
  constructor
  · apply Fin.ext
    rw [hl]
    change (2 * leaf.val + (other.val - 1)) / 2 = leaf.val
    rcases ho with rfl | rfl <;> omega
  · apply Fin.ext
    rw [hr]
    change (2 * leaf.val + (other.val - 1)) % 2 + 1 = other.val
    rcases ho with rfl | rfl <;> omega

end DiskCovering.N19.Hexagon.HalfSelectionData
