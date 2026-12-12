module

public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block000
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block001
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block002
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block003
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block004
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block005
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block006
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block007
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block008
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block009
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block010
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block011
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block012
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block013
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block014
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block015
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block016
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block017
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block018
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block019
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block020
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block021
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block022
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block023
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block024
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block025
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block026
public import DiskCovering.N19.Lower.Residual.HalfSelectionData.Block027

@[expose] public section

/-! The original 217 closed leaves, with the fan and zigzag row in that order. -/
namespace DiskCovering.N19.Lower.Residual.Hexagon.HalfSelectionData
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

def checkedTable : DiskCovering.Exact.Certificate.IndexedBlocks.Checked (fun c : Case => c.check = true) :=
  DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists HalfSelection.Case.check [
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block000.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block000.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block001.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block001.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block002.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block002.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block003.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block003.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block004.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block004.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block005.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block005.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block006.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block006.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block007.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block007.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block008.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block008.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block009.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block009.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block010.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block010.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block011.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block011.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block012.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block012.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block013.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block013.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block014.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block014.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block015.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block015.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block016.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block016.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block017.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block017.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block018.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block018.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block019.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block019.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block020.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block020.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block021.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block021.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block022.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block022.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block023.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block023.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block024.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block024.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block025.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block025.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block026.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block026.actual_check⟩,
    ⟨DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block027.actual, DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block027.actual_check⟩
  ]

theorem source_count : checkedTable.val.size = 434 := by
  rw [checkedTable, DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists_size]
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

end DiskCovering.N19.Lower.Residual.Hexagon.HalfSelectionData
