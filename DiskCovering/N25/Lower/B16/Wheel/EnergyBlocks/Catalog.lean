module

public import DiskCovering.Exact.Certificate.DecodedBlocks
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Headers
public import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block000
public import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block001
public import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block002
public import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block003
public import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block004
public import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block005
public import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block006
public import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block007
public import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block008
public import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block009
public import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block010
public import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block011
public import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block012
public import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block013
public import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block014
public import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block015
public import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block016
public import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block017
public import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block018
public import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block019
meta import DiskCovering.Exact.Certificate.DecodedBlocks
meta import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Headers
meta import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block000
meta import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block001
meta import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block002
meta import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block003
meta import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block004
meta import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block005
meta import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block006
meta import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block007
meta import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block008
meta import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block009
meta import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block010
meta import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block011
meta import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block012
meta import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block013
meta import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block014
meta import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block015
meta import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block016
meta import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block017
meta import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block018
meta import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Block019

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

namespace DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Catalog
open DiskCovering.N25.Lower.B16.Wheel.Energy (Header Model parseFull parseHeaders parse_compatible)
open DiskCovering.Geometry.Basic (length)

abbrev Code := DiskCovering.N25.Lower.B16.Wheel.Energy.Code
abbrev Row := Model
abbrev Projected := Header
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B16.Wheel.Energy.Model.check
abbrev decodeFull : Code → Option (List Row) := DiskCovering.N25.Lower.B16.Wheel.Energy.parseFull
abbrev decodeLight : Code → Option (List Projected) := DiskCovering.N25.Lower.B16.Wheel.Energy.parseHeaders
abbrev project : Row → Projected := DiskCovering.N25.Lower.B16.Wheel.Energy.Model.header

/-- Checked row lists in original source order, e.g.
`[⟨Block000.rows, Block000.checked⟩, ...]`. -/
private def blocks : List {rows : List Row // rows.all accept = true} :=
  [
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block000.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block001.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block002.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block003.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block004.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block005.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block006.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block007.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block008.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block009.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block010.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block011.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block012.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block013.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block014.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block015.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block016.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block017.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block018.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block019.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block020.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block021.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block022.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block023.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block024.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block025.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block026.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block027.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block028.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block029.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block030.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block031.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block032.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block033.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block034.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block035.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block036.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block037.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block038.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block039.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block040.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block041.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block042.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block043.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block044.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block045.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block046.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block047.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block048.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block049.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block050.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block051.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block052.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block053.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block054.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block055.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block056.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block057.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block058.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block059.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block060.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block061.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block062.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block063.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block064.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block065.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block066.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block067.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block068.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block069.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block070.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block071.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block072.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block073.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block074.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block075.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block076.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block077.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block078.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block079.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block080.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block081.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block082.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block083.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block084.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block085.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block086.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block087.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block088.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block089.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block090.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block091.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block092.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block093.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block094.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block095.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block096.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block097.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block098.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block099.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block100.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block101.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block102.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block103.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block104.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block105.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block106.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block107.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block108.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block109.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block110.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block111.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block112.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block113.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block114.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block115.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block116.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block117.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block118.checkedRows,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block119.checkedRows]

private def checkedTable : Exact.Certificate.IndexedBlocks.Checked (fun row : Row => accept row = true) :=
  Exact.Certificate.IndexedBlocks.ofCheckedLists accept blocks

@[no_expose] def rows : List Row := (blocks.map Subtype.val).flatten

/-- Decoded block witnesses in the exact same block order, e.g.
`[⟨Block000.code, Block000.rows, Block000.rows_eq, Block000.format_checked⟩, ...]`. -/
private def decodedBlocks : List (Exact.Certificate.IndexedBlocks.DecodedBlock decodeFull) :=
  [
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block000.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block000.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block000.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block000.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block001.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block001.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block001.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block001.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block002.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block002.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block002.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block002.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block003.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block003.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block003.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block003.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block004.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block004.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block004.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block004.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block005.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block005.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block005.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block005.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block006.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block006.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block006.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block006.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block007.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block007.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block007.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block007.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block008.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block008.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block008.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block008.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block009.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block009.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block009.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block009.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block010.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block010.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block010.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block010.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block011.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block011.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block011.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block011.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block012.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block012.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block012.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block012.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block013.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block013.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block013.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block013.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block014.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block014.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block014.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block014.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block015.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block015.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block015.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block015.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block016.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block016.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block016.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block016.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block017.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block017.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block017.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block017.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block018.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block018.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block018.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block018.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block019.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block019.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block019.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block019.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block020.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block020.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block020.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block020.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block021.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block021.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block021.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block021.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block022.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block022.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block022.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block022.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block023.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block023.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block023.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block023.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block024.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block024.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block024.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block024.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block025.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block025.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block025.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block025.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block026.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block026.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block026.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block026.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block027.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block027.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block027.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block027.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block028.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block028.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block028.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block028.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block029.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block029.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block029.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block029.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block030.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block030.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block030.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block030.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block031.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block031.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block031.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block031.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block032.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block032.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block032.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block032.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block033.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block033.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block033.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block033.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block034.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block034.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block034.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block034.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block035.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block035.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block035.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block035.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block036.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block036.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block036.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block036.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block037.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block037.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block037.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block037.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block038.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block038.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block038.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block038.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block039.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block039.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block039.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block039.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block040.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block040.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block040.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block040.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block041.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block041.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block041.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block041.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block042.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block042.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block042.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block042.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block043.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block043.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block043.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block043.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block044.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block044.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block044.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block044.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block045.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block045.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block045.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block045.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block046.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block046.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block046.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block046.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block047.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block047.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block047.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block047.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block048.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block048.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block048.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block048.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block049.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block049.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block049.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block049.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block050.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block050.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block050.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block050.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block051.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block051.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block051.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block051.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block052.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block052.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block052.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block052.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block053.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block053.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block053.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block053.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block054.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block054.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block054.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block054.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block055.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block055.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block055.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block055.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block056.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block056.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block056.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block056.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block057.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block057.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block057.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block057.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block058.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block058.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block058.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block058.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block059.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block059.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block059.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block059.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block060.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block060.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block060.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block060.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block061.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block061.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block061.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block061.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block062.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block062.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block062.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block062.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block063.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block063.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block063.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block063.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block064.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block064.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block064.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block064.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block065.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block065.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block065.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block065.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block066.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block066.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block066.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block066.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block067.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block067.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block067.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block067.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block068.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block068.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block068.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block068.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block069.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block069.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block069.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block069.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block070.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block070.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block070.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block070.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block071.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block071.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block071.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block071.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block072.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block072.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block072.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block072.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block073.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block073.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block073.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block073.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block074.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block074.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block074.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block074.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block075.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block075.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block075.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block075.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block076.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block076.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block076.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block076.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block077.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block077.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block077.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block077.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block078.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block078.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block078.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block078.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block079.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block079.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block079.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block079.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block080.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block080.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block080.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block080.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block081.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block081.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block081.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block081.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block082.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block082.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block082.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block082.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block083.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block083.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block083.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block083.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block084.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block084.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block084.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block084.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block085.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block085.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block085.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block085.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block086.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block086.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block086.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block086.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block087.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block087.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block087.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block087.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block088.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block088.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block088.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block088.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block089.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block089.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block089.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block089.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block090.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block090.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block090.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block090.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block091.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block091.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block091.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block091.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block092.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block092.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block092.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block092.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block093.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block093.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block093.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block093.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block094.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block094.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block094.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block094.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block095.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block095.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block095.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block095.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block096.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block096.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block096.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block096.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block097.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block097.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block097.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block097.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block098.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block098.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block098.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block098.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block099.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block099.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block099.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block099.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block100.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block100.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block100.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block100.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block101.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block101.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block101.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block101.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block102.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block102.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block102.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block102.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block103.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block103.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block103.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block103.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block104.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block104.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block104.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block104.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block105.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block105.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block105.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block105.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block106.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block106.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block106.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block106.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block107.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block107.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block107.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block107.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block108.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block108.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block108.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block108.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block109.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block109.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block109.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block109.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block110.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block110.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block110.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block110.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block111.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block111.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block111.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block111.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block112.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block112.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block112.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block112.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block113.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block113.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block113.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block113.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block114.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block114.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block114.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block114.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block115.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block115.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block115.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block115.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block116.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block116.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block116.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block116.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block117.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block117.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block117.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block117.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block118.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block118.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block118.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block118.format_checked⟩,
  ⟨DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block119.code, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block119.rows, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block119.rows_eq, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block119.format_checked⟩]

/-- Lightweight block codes in the exact same block order, e.g.
`[Block000.code, ...]`. Keep `BlockNNN.rows` out of this list. -/
private def blockCodes : List Code :=
  [
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block000.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block001.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block002.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block003.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block004.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block005.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block006.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block007.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block008.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block009.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block010.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block011.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block012.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block013.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block014.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block015.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block016.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block017.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block018.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block019.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block020.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block021.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block022.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block023.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block024.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block025.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block026.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block027.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block028.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block029.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block030.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block031.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block032.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block033.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block034.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block035.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block036.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block037.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block038.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block039.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block040.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block041.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block042.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block043.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block044.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block045.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block046.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block047.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block048.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block049.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block050.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block051.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block052.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block053.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block054.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block055.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block056.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block057.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block058.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block059.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block060.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block061.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block062.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block063.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block064.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block065.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block066.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block067.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block068.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block069.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block070.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block071.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block072.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block073.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block074.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block075.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block076.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block077.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block078.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block079.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block080.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block081.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block082.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block083.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block084.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block085.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block086.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block087.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block088.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block089.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block090.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block091.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block092.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block093.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block094.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block095.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block096.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block097.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block098.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block099.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block100.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block101.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block102.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block103.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block104.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block105.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block106.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block107.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block108.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block109.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block110.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block111.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block112.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block113.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block114.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block115.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block116.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block117.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block118.code,
  DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Block119.code]

private theorem rows_eq_decodedBlocks :
    rows = (decodedBlocks.map Exact.Certificate.IndexedBlocks.DecodedBlock.rows).flatten := by
  dsimp only [rows, blocks, decodedBlocks]
  rfl

private theorem blockCodes_eq_decodedBlocks :
    blockCodes = decodedBlocks.map Exact.Certificate.IndexedBlocks.DecodedBlock.code := by
  dsimp only [blockCodes, decodedBlocks]
  rfl

private theorem projected_rows_light :
    blockCodes.flatMap (fun c => (decodeLight c).getD []) = DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.sourceRows := by
  native_decide

private theorem projected_rows : rows.map project = DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.sourceRows := by
  rw [rows_eq_decodedBlocks, Exact.Certificate.IndexedBlocks.decodedBlocks_map_project (DiskCovering.N25.Lower.B16.Wheel.Energy.parse_compatible),
    ← blockCodes_eq_decodedBlocks]
  exact projected_rows_light

private theorem checkedTable_size : checkedTable.val.size = rows.length :=
  Exact.Certificate.IndexedBlocks.ofCheckedLists_size_eq accept blocks checkedTable rfl rows rfl

private theorem rows_length : rows.length = 600 := by
  simpa only [List.length_map, DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.sourceSize] using
    congrArg List.length projected_rows

private theorem length_checked : checkedTable.val.size = 600 :=
  checkedTable_size.trans rows_length

@[no_expose] def entries (i : Fin 600) : Row :=
  checkedTable.val.get (i.cast length_checked.symm)

theorem entries_binding (i : Fin 600) :
    entries i = rows.get ⟨i.val, by simpa only [rows_length] using i.isLt⟩ :=
  Exact.Certificate.IndexedBlocks.ofCheckedLists_get_cast accept blocks checkedTable rfl rows rfl
    length_checked entries (fun _ => rfl) i
    (by simpa only [rows_length] using i.isLt)

abbrev sourceData : Fin 600 → Projected := DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.source

theorem sourceData_binding (i : Fin 600) :
    sourceData i = project (entries i) :=
  Exact.Certificate.IndexedBlocks.ofCheckedLists_project_getElem? accept blocks checkedTable rfl rows rfl
    project (DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.sourceRows) projected_rows length_checked entries (fun _ => rfl)
    i (sourceData i) (DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.source_lookup i)

theorem actual_check (i : Fin 600) : accept (entries i) = true :=
  checkedTable.property (i.cast length_checked.symm)

-- Seal assembled catalog accessors when downstream modules project or rewrite
-- across them, consuming `entries_binding`, `sourceData_binding` and `actual_check`.
attribute [irreducible] rows entries

end DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Energy.Catalog
