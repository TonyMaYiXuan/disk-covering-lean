module

public import DiskCovering.Exact.Certificate.DecodedBlocks
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N25.Lower.B16.Wheel.Circuit.Words
public import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block000
public import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block001
public import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block002
public import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block003
public import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block004
public import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block005
public import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block006
public import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block007
public import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block008
public import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block009
public import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block010
public import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block011
public import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block012
meta import DiskCovering.Exact.Certificate.DecodedBlocks
meta import DiskCovering.N25.Lower.B16.Wheel.Circuit.Words
meta import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block000
meta import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block001
meta import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block002
meta import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block003
meta import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block004
meta import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block005
meta import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block006
meta import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block007
meta import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block008
meta import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block009
meta import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block010
meta import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block011
meta import DiskCovering.N25.Lower.B16.Wheel.Circuit.Block012

@[expose] public section

/-! Two-tier catalog assembly for heavy decoded certificate blocks.

1. Heavy arithmetic (`accept`) is already checked once inside each `BlockNNN`
   (`BlockNNN.checked : BlockNNN.rows.all accept = true`).
2. Source-field alignment (`project : Row → Projected`) is verified in this
   catalog by running only the lightweight decoder `decodeLight` on
   `blockCodes = [Block000.code, ...]` via `DecodedBlock` and
   `decodedBlocks_map_project`, never passing `BlockNNN.rows` into `native_decide`.
3. Kernel boundary rules (Lean 4.33):
   - When `BlockNNN.code`, `BlockNNN.parsed`, or `BlockNNN.rows` hold multi-MB
     payloads or heavy decoded structures referenced across modules, mark them
     `attribute [irreducible]` after proving local `rows_eq` / `format_checked` /
     `checked` lemmas; pass that `BlockNNN.rows_eq` into `decodedBlocks`.
   - Keep `blocks`'s subtype predicate syntactically identical to `accept`
     (`rows.all accept = true`), and use `ofCheckedLists_size_eq`,
     `ofCheckedLists_get_cast`, and `ofCheckedLists_project_getElem?` with
     `htable := rfl`, `hflat := rfl`, and explicit `entries`; never unfold
     `IndexedBlocks` assembly primitives. -/

namespace DiskCovering.N25.Lower.B16.Wheel.Circuit.Catalog
open DiskCovering.Geometry.Basic (length)

abbrev Code := DiskCovering.N25.Lower.B16.Wheel.Circuit.Code
abbrev Row := Entry
abbrev Projected := Array Nat
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B16.Wheel.Circuit.Entry.check
abbrev decodeFull : Code → Option (List Row) := DiskCovering.N25.Lower.B16.Wheel.Circuit.parse
abbrev decodeLight : Code → Option (List Projected) := DiskCovering.N25.Lower.B16.Wheel.Circuit.light
abbrev project : Row → Projected := DiskCovering.N25.Lower.B16.Wheel.Circuit.Entry.digits

/-- Checked row lists in original source order, e.g.
`[⟨Block000.rows, Block000.checked⟩, ...]`. -/
private def blocks : List {rows : List Row // rows.all accept = true} :=
  [
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block000.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block001.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block002.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block003.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block004.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block005.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block006.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block007.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block008.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block009.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block010.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block011.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block012.checkedRows]

private def checkedTable : Exact.Certificate.IndexedBlocks.Checked (fun row : Row => accept row = true) :=
  Exact.Certificate.IndexedBlocks.ofCheckedLists accept blocks

@[no_expose] def rows : List Row := (blocks.map Subtype.val).flatten

/-- Decoded block witnesses in the exact same block order, e.g.
`[⟨Block000.code, Block000.rows, Block000.rows_eq, Block000.format_checked⟩, ...]`. -/
private def decodedBlocks : List (Exact.Certificate.IndexedBlocks.DecodedBlock decodeFull) :=
  [
  ⟨DiskCovering.N25.Lower.B16.Wheel.Circuit.Block000.code, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block000.rows, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block000.rows_eq, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block000.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.Circuit.Block001.code, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block001.rows, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block001.rows_eq, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block001.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.Circuit.Block002.code, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block002.rows, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block002.rows_eq, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block002.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.Circuit.Block003.code, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block003.rows, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block003.rows_eq, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block003.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.Circuit.Block004.code, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block004.rows, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block004.rows_eq, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block004.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.Circuit.Block005.code, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block005.rows, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block005.rows_eq, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block005.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.Circuit.Block006.code, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block006.rows, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block006.rows_eq, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block006.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.Circuit.Block007.code, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block007.rows, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block007.rows_eq, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block007.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.Circuit.Block008.code, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block008.rows, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block008.rows_eq, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block008.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.Circuit.Block009.code, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block009.rows, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block009.rows_eq, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block009.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.Circuit.Block010.code, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block010.rows, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block010.rows_eq, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block010.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.Circuit.Block011.code, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block011.rows, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block011.rows_eq, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block011.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.Circuit.Block012.code, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block012.rows, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block012.rows_eq, DiskCovering.N25.Lower.B16.Wheel.Circuit.Block012.format_checked⟩]

/-- Lightweight block codes in the exact same block order, e.g.
`[Block000.code, ...]`. Keep `BlockNNN.rows` out of this list. -/
private def blockCodes : List Code :=
  [
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block000.code,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block001.code,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block002.code,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block003.code,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block004.code,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block005.code,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block006.code,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block007.code,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block008.code,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block009.code,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block010.code,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block011.code,
  DiskCovering.N25.Lower.B16.Wheel.Circuit.Block012.code]

private theorem rows_eq_decodedBlocks :
    rows = (decodedBlocks.map Exact.Certificate.IndexedBlocks.DecodedBlock.rows).flatten := by
  dsimp only [rows, blocks, decodedBlocks]
  rfl

private theorem blockCodes_eq_decodedBlocks :
    blockCodes = decodedBlocks.map Exact.Certificate.IndexedBlocks.DecodedBlock.code := by
  dsimp only [blockCodes, decodedBlocks]
  rfl

private theorem projected_rows_light :
    blockCodes.flatMap (fun c => (decodeLight c).getD []) = DiskCovering.N25.Lower.B16.Wheel.Circuit.words := by
  native_decide

private theorem projected_rows : rows.map project = DiskCovering.N25.Lower.B16.Wheel.Circuit.words := by
  rw [rows_eq_decodedBlocks, Exact.Certificate.IndexedBlocks.decodedBlocks_map_project (DiskCovering.N25.Lower.B16.Wheel.Circuit.compatible),
    ← blockCodes_eq_decodedBlocks]
  exact projected_rows_light

private theorem checkedTable_size : checkedTable.val.size = rows.length :=
  Exact.Certificate.IndexedBlocks.ofCheckedLists_size_eq accept blocks checkedTable rfl rows rfl

private theorem rows_length : rows.length = 1608 := by
  simpa only [List.length_map, DiskCovering.N25.Lower.B16.Wheel.Circuit.wordCount] using
    congrArg List.length projected_rows

private theorem length_checked : checkedTable.val.size = 1608 :=
  checkedTable_size.trans rows_length

@[no_expose] def entries (i : Fin 1608) : Row :=
  checkedTable.val.get (i.cast length_checked.symm)

theorem entries_binding (i : Fin 1608) :
    entries i = rows.get ⟨i.val, by simpa only [rows_length] using i.isLt⟩ :=
  Exact.Certificate.IndexedBlocks.ofCheckedLists_get_cast accept blocks checkedTable rfl rows rfl
    length_checked entries (fun _ => rfl) i
    (by simpa only [rows_length] using i.isLt)

abbrev sourceData : Fin 1608 → Projected := DiskCovering.N25.Lower.B16.Wheel.Circuit.digits

theorem sourceData_binding (i : Fin 1608) :
    sourceData i = project (entries i) :=
  Exact.Certificate.IndexedBlocks.ofCheckedLists_project_getElem? accept blocks checkedTable rfl rows rfl
    project (DiskCovering.N25.Lower.B16.Wheel.Circuit.words) projected_rows length_checked entries (fun _ => rfl)
    i (sourceData i) (DiskCovering.N25.Lower.B16.Wheel.Circuit.digit_lookup i)

theorem actual_check (i : Fin 1608) : accept (entries i) = true :=
  checkedTable.property (i.cast length_checked.symm)

-- Seal assembled catalog accessors when downstream modules project or rewrite
-- across them, consuming `entries_binding`, `sourceData_binding` and `actual_check`.
attribute [irreducible] rows entries

end DiskCovering.N25.Lower.B16.Wheel.Circuit.Catalog
