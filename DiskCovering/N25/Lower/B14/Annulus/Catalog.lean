module

public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N25.Lower.B14.Annulus.Block000
public import DiskCovering.N25.Lower.B14.Annulus.Block001
public import DiskCovering.N25.Lower.B14.Annulus.Block002
public import DiskCovering.N25.Lower.B14.Annulus.Block003
public import DiskCovering.N25.Lower.B14.Annulus.Block004
public import DiskCovering.N25.Lower.B14.Annulus.Block005
public import DiskCovering.N25.Lower.B14.Annulus.Block006
public import DiskCovering.N25.Lower.B14.Annulus.Block007
public import DiskCovering.N25.Lower.B14.Annulus.Block008
public import DiskCovering.N25.Lower.B14.Annulus.Block009
public import DiskCovering.N25.Lower.B14.Annulus.Block010
public import DiskCovering.N25.Lower.B14.Annulus.Block011

@[expose] public section

namespace DiskCovering.N25.Lower.B14.Annulus
open Geometry.Basic (length)

abbrev Row := Classification.B14AnnularForm.Row
abbrev accept : Row → Bool := Classification.B14AnnularForm.check

/-- Supply the checked blocks in the original row order. Each member can
be the `checkedRows` from a packed block, or a checked plain list. A block
that references checked source certificates can prove the source part from
those theorems, evaluate the new finite conditions once for the block, and
combine the two proofs into `rows.all accept = true`. -/
def blocks : List {rows : List Row // rows.all accept = true} := [
  ⟨Block000.publication.val.rows,Block000.publication.val.checked⟩,
  ⟨Block001.publication.val.rows,Block001.publication.val.checked⟩,
  ⟨Block002.publication.val.rows,Block002.publication.val.checked⟩,
  ⟨Block003.publication.val.rows,Block003.publication.val.checked⟩,
  ⟨Block004.publication.val.rows,Block004.publication.val.checked⟩,
  ⟨Block005.publication.val.rows,Block005.publication.val.checked⟩,
  ⟨Block006.publication.val.rows,Block006.publication.val.checked⟩,
  ⟨Block007.publication.val.rows,Block007.publication.val.checked⟩,
  ⟨Block008.publication.val.rows,Block008.publication.val.checked⟩,
  ⟨Block009.publication.val.rows,Block009.publication.val.checked⟩,
  ⟨Block010.publication.val.rows,Block010.publication.val.checked⟩,
  ⟨Block011.publication.val.rows,Block011.publication.val.checked⟩]

/-- Use the original list for consumers that locate rows by membership or key. -/
private def checkedRows := Exact.Certificate.IndexedBlocks.flattenCheckedLists accept blocks

@[no_expose] def actual : List Row := checkedRows.val

/-- The original list and its proof are also the whole-list `actual_check`
export for an existing consumer that already uses that name. -/
theorem all_checked : actual.all accept = true := checkedRows.property

theorem checked_of_mem (row : Row) (member : row ∈ actual) :
    accept row = true := List.all_eq_true.mp all_checked row member

/-- Use the same ordered blocks when consumers take an original row index. -/
def checkedTable : Exact.Certificate.IndexedBlocks.Checked (fun row => accept row = true) :=
  Exact.Certificate.IndexedBlocks.ofCheckedLists accept blocks

/-- Use the individual block lengths to recover a fixed source row count. -/
theorem checkedTable_size :
    checkedTable.val.size = (blocks.map (List.length ∘ Subtype.val)).sum :=
  Exact.Certificate.IndexedBlocks.ofCheckedLists_size accept blocks

/-- Relate the indexed table size directly to `actual.length` without unfolding rows. -/
theorem checkedTable_size_actual : checkedTable.val.size = actual.length :=
  Exact.Certificate.IndexedBlocks.ofCheckedLists_size_eq accept blocks checkedTable rfl actual rfl

theorem actual_check (i : Fin checkedTable.val.size) :
    accept (checkedTable.val.get i) = true := checkedTable.property i

theorem row_binding (i : Fin checkedTable.val.size) :
    actual[i.val]? = some (checkedTable.val.get i) := by
  have hrows : actual = (blocks.map Subtype.val).flatten := rfl
  rw [hrows, ← List.map_id (blocks.map Subtype.val).flatten]
  exact Exact.Certificate.IndexedBlocks.ofCheckedLists_getElem?_map accept blocks id i

open Classification.B14AnnularForm (PublicBlock Shape footprint)

abbrev Listed (r : Row) : Prop := r∈actual

theorem listed_checked {r : Row} (h : Listed r) : accept r=true := checked_of_mem r h

def publicBlocks : List PublicBlock := [
  Block000.publication.val,
  Block001.publication.val,
  Block002.publication.val,
  Block003.publication.val,
  Block004.publication.val,
  Block005.publication.val,
  Block006.publication.val,
  Block007.publication.val,
  Block008.publication.val,
  Block009.publication.val,
  Block010.publication.val,
  Block011.publication.val]

private theorem aligned : ∀ (bs : List PublicBlock),
    (bs.flatMap Classification.B14AnnularForm.PublicBlock.rows).map footprint=bs.flatMap Classification.B14AnnularForm.PublicBlock.shapes := by
  intro bs
  induction bs with
  | nil => rfl
  | cons b rest ih => simp only [List.flatMap_cons,List.map_append,b.aligned,ih]

theorem shape_exists {s : Shape} (h : s∈shapes) : ∃ r,Listed r ∧ footprint r=s := by
  have ha : actual=publicBlocks.flatMap Classification.B14AnnularForm.PublicBlock.rows := rfl
  have hp : publicBlocks.flatMap Classification.B14AnnularForm.PublicBlock.shapes=shapes := by
    simp only [publicBlocks,shapes,List.flatMap_cons,List.flatMap_nil,List.flatten_cons,List.flatten_nil,
      Block000.publication.property, Block001.publication.property, Block002.publication.property, Block003.publication.property, Block004.publication.property, Block005.publication.property, Block006.publication.property, Block007.publication.property, Block008.publication.property, Block009.publication.property, Block010.publication.property, Block011.publication.property]
  have hlist : actual.map footprint=shapes := by rw [ha,aligned,hp]
  rw [←hlist] at h
  exact List.mem_map.mp h

end DiskCovering.N25.Lower.B14.Annulus
