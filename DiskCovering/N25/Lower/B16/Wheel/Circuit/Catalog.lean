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

namespace DiskCovering.N25.B16.Wheel.Circuit.Catalog

abbrev Code := Circuit.Code
abbrev Row := Entry
abbrev Projected := Array Nat
abbrev accept : Row → Bool := Entry.check
abbrev decodeFull : Code → Option (List Row) := Circuit.parse
abbrev decodeLight : Code → Option (List Projected) := Circuit.light
abbrev project : Row → Projected := Entry.digits

/-- Checked row lists in original source order, e.g.
`[⟨Block000.rows, Block000.checked⟩, ...]`. -/
private def blocks : List {rows : List Row // rows.all accept = true} :=
  [
  Block000.checkedRows,
  Block001.checkedRows,
  Block002.checkedRows,
  Block003.checkedRows,
  Block004.checkedRows,
  Block005.checkedRows,
  Block006.checkedRows,
  Block007.checkedRows,
  Block008.checkedRows,
  Block009.checkedRows,
  Block010.checkedRows,
  Block011.checkedRows,
  Block012.checkedRows]

private def checkedTable : IndexedBlocks.Checked (fun row : Row => accept row = true) :=
  IndexedBlocks.ofCheckedLists accept blocks

@[no_expose] def rows : List Row := (blocks.map Subtype.val).flatten

/-- Decoded block witnesses in the exact same block order, e.g.
`[⟨Block000.code, Block000.rows, Block000.rows_eq, Block000.format_checked⟩, ...]`. -/
private def decodedBlocks : List (IndexedBlocks.DecodedBlock decodeFull) :=
  [
  ⟨Block000.code, Block000.rows, Block000.rows_eq, Block000.format_checked⟩,
  ⟨Block001.code, Block001.rows, Block001.rows_eq, Block001.format_checked⟩,
  ⟨Block002.code, Block002.rows, Block002.rows_eq, Block002.format_checked⟩,
  ⟨Block003.code, Block003.rows, Block003.rows_eq, Block003.format_checked⟩,
  ⟨Block004.code, Block004.rows, Block004.rows_eq, Block004.format_checked⟩,
  ⟨Block005.code, Block005.rows, Block005.rows_eq, Block005.format_checked⟩,
  ⟨Block006.code, Block006.rows, Block006.rows_eq, Block006.format_checked⟩,
  ⟨Block007.code, Block007.rows, Block007.rows_eq, Block007.format_checked⟩,
  ⟨Block008.code, Block008.rows, Block008.rows_eq, Block008.format_checked⟩,
  ⟨Block009.code, Block009.rows, Block009.rows_eq, Block009.format_checked⟩,
  ⟨Block010.code, Block010.rows, Block010.rows_eq, Block010.format_checked⟩,
  ⟨Block011.code, Block011.rows, Block011.rows_eq, Block011.format_checked⟩,
  ⟨Block012.code, Block012.rows, Block012.rows_eq, Block012.format_checked⟩]

/-- Lightweight block codes in the exact same block order, e.g.
`[Block000.code, ...]`. Keep `BlockNNN.rows` out of this list. -/
private def blockCodes : List Code :=
  [
  Block000.code,
  Block001.code,
  Block002.code,
  Block003.code,
  Block004.code,
  Block005.code,
  Block006.code,
  Block007.code,
  Block008.code,
  Block009.code,
  Block010.code,
  Block011.code,
  Block012.code]

private theorem rows_eq_decodedBlocks :
    rows = (decodedBlocks.map IndexedBlocks.DecodedBlock.rows).flatten := by
  dsimp only [rows, blocks, decodedBlocks]
  rfl

private theorem blockCodes_eq_decodedBlocks :
    blockCodes = decodedBlocks.map IndexedBlocks.DecodedBlock.code := by
  dsimp only [blockCodes, decodedBlocks]
  rfl

private theorem projected_rows_light :
    blockCodes.flatMap (fun c => (decodeLight c).getD []) = Circuit.words := by
  native_decide

private theorem projected_rows : rows.map project = Circuit.words := by
  rw [rows_eq_decodedBlocks, IndexedBlocks.decodedBlocks_map_project (Circuit.compatible),
    ← blockCodes_eq_decodedBlocks]
  exact projected_rows_light

private theorem checkedTable_size : checkedTable.val.size = rows.length :=
  IndexedBlocks.ofCheckedLists_size_eq accept blocks checkedTable rfl rows rfl

private theorem rows_length : rows.length = 1608 := by
  simpa only [List.length_map, Circuit.wordCount] using
    congrArg List.length projected_rows

private theorem length_checked : checkedTable.val.size = 1608 :=
  checkedTable_size.trans rows_length

@[no_expose] def entries (i : Fin 1608) : Row :=
  checkedTable.val.get (i.cast length_checked.symm)

theorem entries_binding (i : Fin 1608) :
    entries i = rows.get ⟨i.val, by simpa only [rows_length] using i.isLt⟩ :=
  IndexedBlocks.ofCheckedLists_get_cast accept blocks checkedTable rfl rows rfl
    length_checked entries (fun _ => rfl) i
    (by simpa only [rows_length] using i.isLt)

abbrev sourceData : Fin 1608 → Projected := Circuit.digits

theorem sourceData_binding (i : Fin 1608) :
    sourceData i = project (entries i) :=
  IndexedBlocks.ofCheckedLists_project_getElem? accept blocks checkedTable rfl rows rfl
    project (Circuit.words) projected_rows length_checked entries (fun _ => rfl)
    i (sourceData i) (Circuit.digit_lookup i)

theorem actual_check (i : Fin 1608) : accept (entries i) = true :=
  checkedTable.property (i.cast length_checked.symm)

-- Seal assembled catalog accessors when downstream modules project or rewrite
-- across them, consuming `entries_binding`, `sourceData_binding` and `actual_check`.
attribute [irreducible] rows entries

end DiskCovering.N25.B16.Wheel.Circuit.Catalog
