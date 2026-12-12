module

public import DiskCovering.N25.Lower.B15.PhaseExtra.Catalog
public import DiskCovering.N25.Lower.B15.PhaseArea.Catalog
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block000
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block001
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block002
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block003
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block004
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block005
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block006
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block007
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block008
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block009
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block010
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block011
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block012
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block013
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block014
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block015
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block016
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block017
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block018
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block019
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block020
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block021
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block022
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block023
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block024
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block025
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block026
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block027
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block028
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block029
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block030
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block031
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block032
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block033
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block034
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block035
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block036
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block037
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block038
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block039
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block040
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block041
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block042
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block043
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block044
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block045
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block046
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block047
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block048
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block049
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block050

@[expose] public section

namespace DiskCovering.N25.Lower.B15.PhaseExtra.Wide
open DiskCovering.Geometry.Basic (length)

abbrev Row := DiskCovering.N25.Lower.B15.PhaseExtra.Priced
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.PhaseExtra.ok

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
    ⟨Block011.publication.val.rows,Block011.publication.val.checked⟩,
    ⟨Block012.publication.val.rows,Block012.publication.val.checked⟩,
    ⟨Block013.publication.val.rows,Block013.publication.val.checked⟩,
    ⟨Block014.publication.val.rows,Block014.publication.val.checked⟩,
    ⟨Block015.publication.val.rows,Block015.publication.val.checked⟩,
    ⟨Block016.publication.val.rows,Block016.publication.val.checked⟩,
    ⟨Block017.publication.val.rows,Block017.publication.val.checked⟩,
    ⟨Block018.publication.val.rows,Block018.publication.val.checked⟩,
    ⟨Block019.publication.val.rows,Block019.publication.val.checked⟩,
    ⟨Block020.publication.val.rows,Block020.publication.val.checked⟩,
    ⟨Block021.publication.val.rows,Block021.publication.val.checked⟩,
    ⟨Block022.publication.val.rows,Block022.publication.val.checked⟩,
    ⟨Block023.publication.val.rows,Block023.publication.val.checked⟩,
    ⟨Block024.publication.val.rows,Block024.publication.val.checked⟩,
    ⟨Block025.publication.val.rows,Block025.publication.val.checked⟩,
    ⟨Block026.publication.val.rows,Block026.publication.val.checked⟩,
    ⟨Block027.publication.val.rows,Block027.publication.val.checked⟩,
    ⟨Block028.publication.val.rows,Block028.publication.val.checked⟩,
    ⟨Block029.publication.val.rows,Block029.publication.val.checked⟩,
    ⟨Block030.publication.val.rows,Block030.publication.val.checked⟩,
    ⟨Block031.publication.val.rows,Block031.publication.val.checked⟩,
    ⟨Block032.publication.val.rows,Block032.publication.val.checked⟩,
    ⟨Block033.publication.val.rows,Block033.publication.val.checked⟩,
    ⟨Block034.publication.val.rows,Block034.publication.val.checked⟩,
    ⟨Block035.publication.val.rows,Block035.publication.val.checked⟩,
    ⟨Block036.publication.val.rows,Block036.publication.val.checked⟩,
    ⟨Block037.publication.val.rows,Block037.publication.val.checked⟩,
    ⟨Block038.publication.val.rows,Block038.publication.val.checked⟩,
    ⟨Block039.publication.val.rows,Block039.publication.val.checked⟩,
    ⟨Block040.publication.val.rows,Block040.publication.val.checked⟩,
    ⟨Block041.publication.val.rows,Block041.publication.val.checked⟩,
    ⟨Block042.publication.val.rows,Block042.publication.val.checked⟩,
    ⟨Block043.publication.val.rows,Block043.publication.val.checked⟩,
    ⟨Block044.publication.val.rows,Block044.publication.val.checked⟩,
    ⟨Block045.publication.val.rows,Block045.publication.val.checked⟩,
    ⟨Block046.publication.val.rows,Block046.publication.val.checked⟩,
    ⟨Block047.publication.val.rows,Block047.publication.val.checked⟩,
    ⟨Block048.publication.val.rows,Block048.publication.val.checked⟩,
    ⟨Block049.publication.val.rows,Block049.publication.val.checked⟩,
    ⟨Block050.publication.val.rows,Block050.publication.val.checked⟩
  ]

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

def directory (code : Nat) : List {ls : List Signature // Certified ls} :=
  if code<191463 then
    if code<132787 then
      if code<119203 then
        if code<117067 then
          if code<115087 then
            if code<114167 then
              if code<114079 then
                if code<114063 then
                  if code=101563 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block000.signatures 0 1] else []
                else if code=114063 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block000.signatures 1 1]
                else
                  if code=114067 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block000.signatures 2 4] else []
              else if code=114079 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block000.signatures 6 1]
              else
                if code<114163 then
                  if code=114087 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block000.signatures 7 1] else []
                else if code=114163 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block000.signatures 8 1]
                else
                  []
            else if code=114167 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block000.signatures 9 1]
            else
              if code<114567 then
                if code<114187 then
                  if code=114183 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block000.signatures 10 1] else []
                else if code=114187 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block000.signatures 11 1]
                else
                  if code=114563 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block000.signatures 12 1] else []
              else if code=114567 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block000.signatures 13 1]
              else
                if code<114703 then
                  if code=114587 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block000.signatures 14 1] else []
                else if code=114703 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block000.signatures 15 1]
                else
                  []
          else if code=115087 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block000.signatures 16 1]
          else
            if code<116643 then
              if code<116567 then
                if code<116463 then
                  if code=115187 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block000.signatures 17 1] else []
                else if code=116463 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block000.signatures 18 1]
                else
                  if code=116563 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block000.signatures 19 8] else []
              else if code=116567 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block000.signatures 27 5,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block001.signatures 0 1]
              else
                if code<116587 then
                  if code=116583 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block001.signatures 1 5] else []
                else if code=116587 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block001.signatures 6 3]
                else
                  []
            else if code=116643 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block001.signatures 9 1]
            else
              if code<116683 then
                if code<116667 then
                  if code=116663 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block001.signatures 10 4] else []
                else if code=116667 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block001.signatures 14 1]
                else
                  []
              else if code=116683 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block001.signatures 15 5]
              else
                if code<117063 then
                  if code=116687 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block001.signatures 20 3] else []
                else if code=117063 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block001.signatures 23 2]
                else
                  []
        else if code=117067 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block001.signatures 25 2]
        else
          if code<117563 then
            if code<117187 then
              if code<117103 then
                if code<117083 then
                  if code=117079 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block001.signatures 27 1] else []
                else if code=117083 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block001.signatures 28 1]
                else
                  if code=117087 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block001.signatures 29 2] else []
              else if code=117103 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block001.signatures 31 1]
              else
                if code<117183 then
                  if code=117163 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block002.signatures 0 3] else []
                else if code=117183 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block002.signatures 3 4]
                else
                  []
            else if code=117187 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block002.signatures 7 4]
            else
              if code<117287 then
                if code<117263 then
                  if code=117203 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block002.signatures 11 1] else []
                else if code=117263 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block002.signatures 12 1]
                else
                  if code=117283 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block002.signatures 13 1] else []
              else if code=117287 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block002.signatures 14 2]
              else
                if code<117307 then
                  if code=117303 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block002.signatures 16 2] else []
                else if code=117307 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block002.signatures 18 1]
                else
                  []
          else if code=117563 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block002.signatures 19 1]
          else
            if code<117787 then
              if code<117707 then
                if code<117663 then
                  if code=117567 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block002.signatures 20 1] else []
                else if code=117663 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block002.signatures 21 1]
                else
                  if code=117667 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block002.signatures 22 1] else []
              else if code=117707 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block002.signatures 23 1]
              else
                if code<117767 then
                  if code=117763 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block002.signatures 24 1] else []
                else if code=117767 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block002.signatures 25 1]
                else
                  []
            else if code=117787 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block002.signatures 26 1]
            else
              if code<119063 then
                if code<117807 then
                  if code=117803 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block002.signatures 27 1] else []
                else if code=117807 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block002.signatures 28 1]
                else
                  []
              else if code=119063 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block002.signatures 29 1]
              else
                if code<119087 then
                  if code=119067 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block002.signatures 30 1] else []
                else if code=119087 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block002.signatures 31 1]
                else
                  []
      else if code=119203 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 0 1]
      else
        if code<129663 then
          if code<120267 then
            if code<120063 then
              if code<119687 then
                if code<119663 then
                  if code=119563 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 1 1] else []
                else if code=119663 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 2 1]
                else
                  if code=119683 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 3 2] else []
              else if code=119687 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 5 2]
              else
                if code<119807 then
                  if code=119703 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 7 2] else []
                else if code=119807 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 9 1]
                else
                  []
            else if code=120063 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 10 1]
            else
              if code<120187 then
                if code<120163 then
                  if code=120067 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 11 1] else []
                else if code=120163 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 12 1]
                else
                  if code=120167 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 13 1] else []
              else if code=120187 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 14 1]
              else
                if code<120263 then
                  if code=120207 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 15 1] else []
                else if code=120263 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 16 1]
                else
                  []
          else if code=120267 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 17 1]
          else
            if code<127587 then
              if code<127063 then
                if code<120307 then
                  if code=120287 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 18 1] else []
                else if code=120307 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 19 2]
                else
                  if code=126687 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 21 1] else []
              else if code=127063 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 22 1]
              else
                if code<127187 then
                  if code=127167 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 23 1] else []
                else if code=127187 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 24 1]
                else
                  []
            else if code=127587 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 25 1]
            else
              if code<129187 then
                if code<129067 then
                  if code=129063 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 26 4] else []
                else if code=129067 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 30 1]
                else
                  []
              else if code=129187 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block003.signatures 31 1]
              else
                if code<129567 then
                  if code=129563 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 0 1] else []
                else if code=129567 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 1 1]
                else
                  []
        else if code=129663 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 2 2]
        else
          if code<132183 then
            if code<131563 then
              if code<129707 then
                if code<129687 then
                  if code=129683 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 4 2] else []
                else if code=129687 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 6 1]
                else
                  if code=129703 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 7 1] else []
              else if code=129707 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 8 1]
              else
                if code<130307 then
                  if code=129807 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 9 1] else []
                else if code=130307 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 10 1]
                else
                  []
            else if code=131563 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 11 1]
            else
              if code<132063 then
                if code<131587 then
                  if code=131567 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 12 1] else []
                else if code=131587 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 13 1]
                else
                  []
              else if code=132063 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 14 1]
              else
                if code<132167 then
                  if code=132163 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 15 2] else []
                else if code=132167 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 17 1]
                else
                  []
          else if code=132183 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 18 1]
          else
            if code<132683 then
              if code<132587 then
                if code<132563 then
                  if code=132187 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 19 1] else []
                else if code=132563 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 20 1]
                else
                  if code=132567 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 21 1] else []
              else if code=132587 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 22 1]
              else
                if code<132667 then
                  if code=132663 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 23 1] else []
                else if code=132667 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 24 1]
                else
                  []
            else if code=132683 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 25 1]
            else
              if code<132763 then
                if code<132707 then
                  if code=132687 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 26 1] else []
                else if code=132707 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 27 1]
                else
                  []
              else if code=132763 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 28 1]
              else
                if code<132783 then
                  if code=132767 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 29 1] else []
                else if code=132783 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 30 1]
                else
                  []
    else if code=132787 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block004.signatures 31 1,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block005.signatures 0 1]
    else
      if code<180067 then
        if code<179163 then
          if code<177087 then
            if code<176563 then
              if code<164067 then
                if code<145187 then
                  if code=144687 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block005.signatures 1 1] else []
                else if code=145187 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block005.signatures 2 1]
                else
                  if code=164063 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block005.signatures 3 1] else []
              else if code=164067 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block005.signatures 4 1]
              else
                if code<176559 then
                  if code=176463 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block005.signatures 5 1] else []
                else if code=176559 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block005.signatures 6 1]
                else
                  []
            else if code=176563 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block005.signatures 7 4]
            else
              if code<176667 then
                if code<176579 then
                  if code=176567 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block005.signatures 11 3] else []
                else if code=176579 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block005.signatures 14 1]
                else
                  if code=176663 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block005.signatures 15 1] else []
              else if code=176667 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block005.signatures 16 1]
              else
                if code<177067 then
                  if code=177063 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block005.signatures 17 4] else []
                else if code=177067 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block005.signatures 21 3]
                else
                  []
          else if code=177087 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block005.signatures 24 1]
          else
            if code<179059 then
              if code<177687 then
                if code<177187 then
                  if code=177183 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block005.signatures 25 1] else []
                else if code=177187 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block005.signatures 26 2]
                else
                  if code=177587 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block005.signatures 28 1] else []
              else if code=177687 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block005.signatures 29 1]
              else
                if code<179043 then
                  if code=178963 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block005.signatures 30 1] else []
                else if code=179043 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block005.signatures 31 1]
                else
                  []
            else if code=179059 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block006.signatures 0 1]
            else
              if code<179079 then
                if code<179067 then
                  if code=179063 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block006.signatures 1 14] else []
                else if code=179067 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block006.signatures 15 6]
                else
                  []
              else if code=179079 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block006.signatures 21 1]
              else
                if code<179143 then
                  if code=179087 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block006.signatures 22 8] else []
                else if code=179143 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block006.signatures 30 1]
                else
                  []
        else if code=179163 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block006.signatures 31 1,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block007.signatures 0 2]
        else
          if code<179667 then
            if code<179563 then
              if code<179203 then
                if code<179183 then
                  if code=179167 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block007.signatures 2 1] else []
                else if code=179183 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block007.signatures 3 1]
                else
                  if code=179187 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block007.signatures 4 7] else []
              else if code=179203 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block007.signatures 11 1]
              else
                if code<179463 then
                  if code=179287 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block007.signatures 12 1] else []
                else if code=179463 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block007.signatures 13 6]
                else
                  []
            else if code=179563 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block007.signatures 19 9]
            else
              if code<179587 then
                if code<179579 then
                  if code=179567 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block007.signatures 28 4,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block008.signatures 0 7] else []
                else if code=179579 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block008.signatures 7 1]
                else
                  if code=179583 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block008.signatures 8 3] else []
              else if code=179587 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block008.signatures 11 10]
              else
                if code<179663 then
                  if code=179659 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block008.signatures 21 1] else []
                else if code=179663 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block008.signatures 22 10]
                else
                  []
          else if code=179667 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block009.signatures 0 2]
          else
            if code<179767 then
              if code<179703 then
                if code<179683 then
                  if code=179679 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block009.signatures 2 1] else []
                else if code=179683 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block009.signatures 3 12]
                else
                  if code=179687 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block009.signatures 15 5] else []
              else if code=179703 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block009.signatures 20 4]
              else
                if code<179763 then
                  if code=179707 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block009.signatures 24 3] else []
                else if code=179763 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block009.signatures 27 3]
                else
                  []
            else if code=179767 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block009.signatures 30 1]
            else
              if code<179803 then
                if code<179787 then
                  if code=179783 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block009.signatures 31 1] else []
                else if code=179787 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block010.signatures 0 7]
                else
                  []
              else if code=179803 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block010.signatures 7 4]
              else
                if code<180063 then
                  if code=179807 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block010.signatures 11 3] else []
                else if code=180063 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block010.signatures 14 2]
                else
                  []
      else if code=180067 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block010.signatures 16 1]
      else
        if code<182287 then
          if code<181667 then
            if code<180267 then
              if code<180187 then
                if code<180163 then
                  if code=180087 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block010.signatures 17 1] else []
                else if code=180163 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block010.signatures 18 1]
                else
                  if code=180167 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block010.signatures 19 1] else []
              else if code=180187 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block010.signatures 20 3]
              else
                if code<180263 then
                  if code=180207 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block010.signatures 23 1] else []
                else if code=180263 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block010.signatures 24 2]
                else
                  []
            else if code=180267 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block010.signatures 26 2]
            else
              if code<181563 then
                if code<180287 then
                  if code=180283 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block010.signatures 28 3] else []
                else if code=180287 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block010.signatures 31 1,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block011.signatures 0 9]
                else
                  if code=180303 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block011.signatures 9 3] else []
              else if code=181563 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block011.signatures 12 1]
              else
                if code<181587 then
                  if code=181567 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block011.signatures 13 1] else []
                else if code=181587 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block011.signatures 14 1]
                else
                  []
          else if code=181667 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block011.signatures 15 1]
          else
            if code<182167 then
              if code<182067 then
                if code<181707 then
                  if code=181683 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block011.signatures 16 1] else []
                else if code=181707 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block011.signatures 17 1]
                else
                  if code=182063 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block011.signatures 18 6] else []
              else if code=182067 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block011.signatures 24 2]
              else
                if code<182163 then
                  if code=182087 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block011.signatures 26 1] else []
                else if code=182163 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block011.signatures 27 5]
                else
                  []
            else if code=182167 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block012.signatures 0 1]
            else
              if code<182203 then
                if code<182187 then
                  if code=182183 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block012.signatures 1 1] else []
                else if code=182187 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block012.signatures 2 7]
                else
                  []
              else if code=182203 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block012.signatures 9 2]
              else
                if code<182267 then
                  if code=182207 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block012.signatures 11 1] else []
                else if code=182267 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block012.signatures 12 2]
                else
                  []
        else if code=182287 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block012.signatures 14 4]
        else
          if code<183187 then
            if code<182703 then
              if code<182667 then
                if code<182587 then
                  if code=182563 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block012.signatures 18 2] else []
                else if code=182587 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block012.signatures 20 1]
                else
                  if code=182663 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block012.signatures 21 1] else []
              else if code=182667 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block012.signatures 22 1]
              else
                if code<182687 then
                  if code=182683 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block012.signatures 23 2] else []
                else if code=182687 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block012.signatures 25 7,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block013.signatures 0 6]
                else
                  []
            else if code=182703 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block013.signatures 6 1]
            else
              if code<182783 then
                if code<182767 then
                  if code=182763 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block013.signatures 7 2] else []
                else if code=182767 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block013.signatures 9 2]
                else
                  []
              else if code=182783 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block013.signatures 11 4]
              else
                if code<182803 then
                  if code=182787 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block013.signatures 15 9] else []
                else if code=182803 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block013.signatures 24 2]
                else
                  []
          else if code=183187 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block013.signatures 26 1]
          else
            if code<189079 then
              if code<189059 then
                if code<185187 then
                  if code=183287 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block013.signatures 27 1] else []
                else if code=185187 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block013.signatures 28 1]
                else
                  if code=185287 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block013.signatures 29 1] else []
              else if code=189059 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block013.signatures 30 1]
              else
                if code<189067 then
                  if code=189063 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block013.signatures 31 1,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block014.signatures 0 3] else []
                else if code=189067 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block014.signatures 3 1]
                else
                  []
            else if code=189079 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block014.signatures 4 1]
            else
              if code<189163 then
                if code<189087 then
                  if code=189083 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block014.signatures 5 2] else []
                else if code=189087 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block014.signatures 7 3]
                else
                  []
              else if code=189163 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block014.signatures 10 1]
              else
                if code<189663 then
                  if code=189167 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block014.signatures 11 1] else []
                else if code=189663 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block014.signatures 12 2]
                else
                  []
  else if code=191463 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block014.signatures 14 3]
  else
    if code<254659 then
      if code<194703 then
        if code<192283 then
          if code<192067 then
            if code<191663 then
              if code<191567 then
                if code<191559 then
                  if code=191543 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block014.signatures 17 1] else []
                else if code=191559 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block014.signatures 18 3]
                else
                  if code=191563 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block014.signatures 21 11] else []
              else if code=191567 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block015.signatures 0 3]
              else
                if code<191583 then
                  if code=191579 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block015.signatures 3 1] else []
                else if code=191583 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block015.signatures 4 1]
                else
                  []
            else if code=191663 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block015.signatures 5 4]
            else
              if code<192043 then
                if code<191683 then
                  if code=191667 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block015.signatures 9 2] else []
                else if code=191683 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block015.signatures 11 1]
                else
                  if code=191687 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block015.signatures 12 9] else []
              else if code=192043 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block015.signatures 21 2]
              else
                if code<192063 then
                  if code=192059 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block015.signatures 23 1] else []
                else if code=192063 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block015.signatures 24 8,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block016.signatures 0 5]
                else
                  []
          else if code=192067 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block016.signatures 5 13]
          else
            if code<192179 then
              if code<192159 then
                if code<192087 then
                  if code=192079 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block016.signatures 18 1] else []
                else if code=192087 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block016.signatures 19 13,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block017.signatures 0 2]
                else
                  if code=192143 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block017.signatures 2 1] else []
              else if code=192159 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block017.signatures 3 2]
              else
                if code<192167 then
                  if code=192163 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block017.signatures 5 15] else []
                else if code=192167 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block017.signatures 20 12,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block018.signatures 0 5]
                else
                  []
            else if code=192179 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block018.signatures 5 3]
            else
              if code<192203 then
                if code<192187 then
                  if code=192183 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block018.signatures 8 16] else []
                else if code=192187 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block018.signatures 24 8,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block019.signatures 0 17]
                else
                  []
              else if code=192203 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block019.signatures 17 2]
              else
                if code<192267 then
                  if code=192263 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block019.signatures 19 1] else []
                else if code=192267 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block019.signatures 20 3]
                else
                  []
        else if code=192283 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block019.signatures 23 1]
        else
          if code<194063 then
            if code<192667 then
              if code<192567 then
                if code<192303 then
                  if code=192287 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block019.signatures 24 8,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block020.signatures 0 8] else []
                else if code=192303 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block020.signatures 8 3]
                else
                  if code=192563 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block020.signatures 11 2] else []
              else if code=192567 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block020.signatures 13 2]
              else
                if code<192663 then
                  if code=192587 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block020.signatures 15 3] else []
                else if code=192663 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block020.signatures 18 5]
                else
                  []
            else if code=192667 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block020.signatures 23 2]
            else
              if code<192767 then
                if code<192703 then
                  if code=192687 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block020.signatures 25 7,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block021.signatures 0 8] else []
                else if code=192703 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block021.signatures 8 2]
                else
                  if code=192763 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block021.signatures 10 2] else []
              else if code=192767 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block021.signatures 12 4]
              else
                if code<192803 then
                  if code=192783 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block021.signatures 16 1] else []
                else if code=192803 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block021.signatures 17 5]
                else
                  []
          else if code=194063 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block021.signatures 22 6]
          else
            if code<194587 then
              if code<194563 then
                if code<194163 then
                  if code=194067 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block021.signatures 28 3] else []
                else if code=194163 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block021.signatures 31 1]
                else
                  if code=194559 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block022.signatures 0 1] else []
              else if code=194563 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block022.signatures 1 11]
              else
                if code<194579 then
                  if code=194567 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block022.signatures 12 1] else []
                else if code=194579 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block022.signatures 13 1]
                else
                  []
            else if code=194587 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block022.signatures 14 6]
            else
              if code<194667 then
                if code<194663 then
                  if code=194659 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block022.signatures 20 3] else []
                else if code=194663 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block022.signatures 23 9,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block023.signatures 0 10]
                else
                  []
              else if code=194667 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block023.signatures 10 11]
              else
                if code<194687 then
                  if code=194683 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block023.signatures 21 11,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block024.signatures 0 17] else []
                else if code=194687 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block024.signatures 17 15,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block025.signatures 0 9]
                else
                  []
      else if code=194703 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block025.signatures 9 4]
      else
        if code<205067 then
          if code<195303 then
            if code<195159 then
              if code<195063 then
                if code<194783 then
                  if code=194767 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block025.signatures 13 2] else []
                else if code=194783 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block025.signatures 15 1]
                else
                  if code=194803 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block025.signatures 16 1] else []
              else if code=195063 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block025.signatures 17 2]
              else
                if code<195083 then
                  if code=195067 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block025.signatures 19 4] else []
                else if code=195083 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block025.signatures 23 1]
                else
                  []
            else if code=195159 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block025.signatures 24 1]
            else
              if code<195203 then
                if code<195167 then
                  if code=195163 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block025.signatures 25 7,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block026.signatures 0 9] else []
                else if code=195167 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block026.signatures 9 10]
                else
                  if code=195183 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block026.signatures 19 13,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block027.signatures 0 3] else []
              else if code=195203 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block027.signatures 3 6]
              else
                if code<195283 then
                  if code=195263 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block027.signatures 9 7] else []
                else if code=195283 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block027.signatures 16 9]
                else
                  []
          else if code=195303 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block027.signatures 25 6]
          else
            if code<197667 then
              if code<197283 then
                if code<197263 then
                  if code=195783 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block027.signatures 31 1,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block028.signatures 0 3] else []
                else if code=197263 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block028.signatures 3 1]
                else
                  if code=197267 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block028.signatures 4 1] else []
              else if code=197283 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block028.signatures 5 3]
              else
                if code<197663 then
                  if code=197303 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block028.signatures 8 2] else []
                else if code=197663 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block028.signatures 10 1]
                else
                  []
            else if code=197667 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block028.signatures 11 1]
            else
              if code<197783 then
                if code<197703 then
                  if code=197683 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block028.signatures 12 1] else []
                else if code=197703 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block028.signatures 13 1]
                else
                  []
              else if code=197783 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block028.signatures 14 2]
              else
                if code<204767 then
                  if code=198283 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block028.signatures 16 2] else []
                else if code=204767 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block028.signatures 18 2]
                else
                  []
        else if code=205067 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block028.signatures 20 1]
        else
          if code<210783 then
            if code<207663 then
              if code<207067 then
                if code<205283 then
                  if code=205163 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block028.signatures 21 1] else []
                else if code=205283 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block028.signatures 22 1]
                else
                  if code=207063 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block028.signatures 23 6] else []
              else if code=207067 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block028.signatures 29 1]
              else
                if code<207203 then
                  if code=207183 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block028.signatures 30 1] else []
                else if code=207203 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block028.signatures 31 1]
                else
                  []
            else if code=207663 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block029.signatures 0 1]
            else
              if code<210163 then
                if code<207783 then
                  if code=207703 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block029.signatures 1 1] else []
                else if code=207783 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block029.signatures 2 4]
                else
                  []
              else if code=210163 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block029.signatures 6 1]
              else
                if code<210283 then
                  if code=210203 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block029.signatures 7 1] else []
                else if code=210283 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block029.signatures 8 3]
                else
                  []
          else if code=210783 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block029.signatures 11 2]
          else
            if code<254063 then
              if code<245163 then
                if code<244663 then
                  if code=244563 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block029.signatures 13 2] else []
                else if code=244663 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block029.signatures 15 3]
                else
                  if code=244683 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block029.signatures 18 3] else []
              else if code=245163 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block029.signatures 21 4]
              else
                if code<254059 then
                  if code=253963 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block029.signatures 25 1] else []
                else if code=254059 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block029.signatures 26 1]
                else
                  []
            else if code=254063 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block029.signatures 27 3]
            else
              if code<254559 then
                if code<254163 then
                  if code=254079 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block029.signatures 30 1] else []
                else if code=254163 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block029.signatures 31 1,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block030.signatures 0 2]
                else
                  []
              else if code=254559 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block030.signatures 2 3]
              else
                if code<254579 then
                  if code=254563 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block030.signatures 5 1] else []
                else if code=254579 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block030.signatures 6 1]
                else
                  []
    else if code=254659 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block030.signatures 7 1]
    else
      if code<494563 then
        if code<489183 then
          if code<269559 then
            if code<257063 then
              if code<255163 then
                if code<254683 then
                  if code=254663 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block030.signatures 8 3] else []
                else if code=254683 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block030.signatures 11 14]
                else
                  if code=254783 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block030.signatures 25 1] else []
              else if code=255163 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block030.signatures 26 4]
              else
                if code<257059 then
                  if code=255183 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block030.signatures 30 1] else []
                else if code=257059 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block030.signatures 31 1,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block031.signatures 0 1]
                else
                  []
            else if code=257063 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block031.signatures 1 1]
            else
              if code<257659 then
                if code<257163 then
                  if code=257159 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block031.signatures 2 1] else []
                else if code=257163 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block031.signatures 3 16]
                else
                  if code=257183 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block031.signatures 19 13,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block032.signatures 0 3] else []
              else if code=257659 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block032.signatures 3 1]
              else
                if code<269543 then
                  if code=257663 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block032.signatures 4 4] else []
                else if code=269543 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block032.signatures 8 1]
                else
                  []
          else if code=269559 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block032.signatures 9 1]
          else
            if code<489059 then
              if code<270159 then
                if code<269659 then
                  if code=269563 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block032.signatures 10 1] else []
                else if code=269659 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block032.signatures 11 6]
                else
                  if code=269663 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block032.signatures 17 2] else []
              else if code=270159 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block032.signatures 19 1]
              else
                if code<488963 then
                  if code=272659 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block032.signatures 20 1] else []
                else if code=488963 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block032.signatures 21 1]
                else
                  []
            else if code=489059 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block032.signatures 22 1]
            else
              if code<489083 then
                if code<489067 then
                  if code=489063 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block032.signatures 23 1] else []
                else if code=489067 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block032.signatures 24 2]
                else
                  []
              else if code=489083 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block032.signatures 26 2]
              else
                if code<489167 then
                  if code=489087 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block032.signatures 28 1] else []
                else if code=489167 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block032.signatures 29 1]
                else
                  []
        else if code=489183 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block032.signatures 30 2]
        else
          if code<491787 then
            if code<491583 then
              if code<491559 then
                if code<491463 then
                  if code=489563 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block033.signatures 0 1] else []
                else if code=491463 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block033.signatures 1 2]
                else
                  if code=491543 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block033.signatures 3 1] else []
              else if code=491559 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block033.signatures 4 1]
              else
                if code<491567 then
                  if code=491563 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block033.signatures 5 9] else []
                else if code=491567 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block033.signatures 14 2]
                else
                  []
            else if code=491583 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block033.signatures 16 4]
            else
              if code<491683 then
                if code<491663 then
                  if code=491587 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block033.signatures 20 8] else []
                else if code=491663 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block033.signatures 28 4,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block034.signatures 0 1]
                else
                  if code=491667 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block034.signatures 1 2] else []
              else if code=491683 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block034.signatures 3 4]
              else
                if code<491707 then
                  if code=491687 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block034.signatures 7 3] else []
                else if code=491707 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block034.signatures 10 1]
                else
                  []
          else if code=491787 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block034.signatures 11 1]
          else
            if code<492167 then
              if code<492087 then
                if code<492067 then
                  if code=492063 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block034.signatures 12 7] else []
                else if code=492067 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block034.signatures 19 6]
                else
                  if code=492083 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block034.signatures 25 2] else []
              else if code=492087 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block034.signatures 27 5]
              else
                if code<492163 then
                  if code=492159 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block035.signatures 0 1] else []
                else if code=492163 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block035.signatures 1 5]
                else
                  []
            else if code=492167 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block035.signatures 6 4]
            else
              if code<492283 then
                if code<492187 then
                  if code=492183 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block035.signatures 10 7] else []
                else if code=492187 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block035.signatures 17 5]
                else
                  []
              else if code=492283 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block035.signatures 22 2]
              else
                if code<492783 then
                  if code=492667 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block035.signatures 24 1] else []
                else if code=492783 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block035.signatures 25 3]
                else
                  []
      else if code=494563 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block035.signatures 28 2]
      else
        if code<505183 then
          if code<504587 then
            if code<504083 then
              if code<504059 then
                if code<494683 then
                  if code=494663 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block035.signatures 30 2] else []
                else if code=494683 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block036.signatures 0 1]
                else
                  if code=504043 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block036.signatures 1 1] else []
              else if code=504059 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block036.signatures 2 1]
              else
                if code<504067 then
                  if code=504063 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block036.signatures 3 8] else []
                else if code=504067 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block036.signatures 11 7]
                else
                  []
            else if code=504083 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block036.signatures 18 4]
            else
              if code<504563 then
                if code<504543 then
                  if code=504163 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block036.signatures 22 5] else []
                else if code=504543 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block036.signatures 27 1]
                else
                  if code=504559 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block036.signatures 28 2] else []
              else if code=504563 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block036.signatures 30 2,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block037.signatures 0 8]
              else
                if code<504583 then
                  if code=504567 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block037.signatures 8 12] else []
                else if code=504583 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block037.signatures 20 5]
                else
                  []
          else if code=504587 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block037.signatures 25 7,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block038.signatures 0 3]
          else
            if code<504707 then
              if code<504667 then
                if code<504659 then
                  if code=504607 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block038.signatures 3 3] else []
                else if code=504659 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block038.signatures 6 2]
                else
                  if code=504663 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block038.signatures 8 18] else []
              else if code=504667 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block038.signatures 26 6,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block039.signatures 0 13]
              else
                if code<504687 then
                  if code=504683 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block039.signatures 13 8] else []
                else if code=504687 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block039.signatures 21 11,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block040.signatures 0 1]
                else
                  []
            else if code=504707 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block040.signatures 1 8]
            else
              if code<504807 then
                if code<504787 then
                  if code=504783 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block040.signatures 9 4] else []
                else if code=504787 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block040.signatures 13 19,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block041.signatures 0 6]
                else
                  []
              else if code=504807 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block041.signatures 6 8]
              else
                if code<505167 then
                  if code=505163 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block041.signatures 14 2] else []
                else if code=505167 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block041.signatures 16 1]
                else
                  []
        else if code=505183 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block041.signatures 17 3]
        else
          if code<507283 then
            if code<507067 then
              if code<505287 then
                if code<505207 then
                  if code=505187 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block041.signatures 20 12,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block042.signatures 0 2] else []
                else if code=505207 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block042.signatures 2 1]
                else
                  if code=505283 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block042.signatures 3 6] else []
              else if code=505287 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block042.signatures 9 11]
              else
                if code<507063 then
                  if code=505787 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block042.signatures 20 1] else []
                else if code=507063 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block042.signatures 21 10]
                else
                  []
            else if code=507067 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block042.signatures 31 1,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block043.signatures 0 9]
            else
              if code<507167 then
                if code<507163 then
                  if code=507083 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block043.signatures 9 1] else []
                else if code=507163 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block043.signatures 10 14]
                else
                  []
              else if code=507167 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block043.signatures 24 8,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block044.signatures 0 9]
              else
                if code<507187 then
                  if code=507183 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block044.signatures 9 20] else []
                else if code=507187 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block044.signatures 29 3,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block045.signatures 0 14]
                else
                  []
          else if code=507283 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block045.signatures 14 4]
          else
            if code<569663 then
              if code<507687 then
                if code<507663 then
                  if code=507287 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block045.signatures 18 14,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block046.signatures 0 6] else []
                else if code=507663 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block046.signatures 6 9]
                else
                  if code=507683 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block046.signatures 15 13] else []
              else if code=507687 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block046.signatures 28 4,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block047.signatures 0 15]
              else
                if code<520183 then
                  if code=507783 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block047.signatures 15 8] else []
                else if code=520183 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block047.signatures 23 2]
                else
                  []
            else if code=569663 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block047.signatures 25 7,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block048.signatures 0 3]
            else
              if code<570183 then
                if code<569687 then
                  if code=569683 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block048.signatures 3 9] else []
                else if code=569687 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block048.signatures 12 14]
                else
                  []
              else if code=570183 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block048.signatures 26 6,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block049.signatures 0 9]
              else
                if code<582787 then
                  if code=570187 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block049.signatures 9 18] else []
                else if code=582787 then [DiskCovering.N25.Lower.B15.PhaseExtra.slice Block049.signatures 27 5,DiskCovering.N25.Lower.B15.PhaseExtra.slice Block050.signatures 0 11]
                else
                  []

def lookup (w : K9.Exterior.NineExterior.Word) (fs : Finset (Finset Nat)) (tip : Option (Fin 15)) : Bool :=
  (directory (wordKey w)).any (fun b=>b.val.any (fun s=>s.holds w fs tip)) ||
    DiskCovering.N25.Lower.B15.PhaseExtra.lookup w fs tip

theorem original {ρ : ℝ} {C : DiskCovering.N25.Lower.Classification.Prepared25 ρ} {w : K9.Exterior.NineExterior.Word}
    (T : K9.Exterior.NineExterior.SparseOriginal C w) (B : K9.Exterior.NineExterior.FanBook.Book C T)
    (K : K9.Exterior.NineExterior.CoreLabels T) (fs : Finset (Finset Nat)) (sub : fs⊆K.faces)
    (hit : lookup w fs B.mark=true) : False := by
  obtain extra|main := Bool.or_eq_true_iff.mp hit
  · obtain ⟨b,_,hit⟩ := List.any_eq_true.mp extra
    obtain ⟨s,hs,yes⟩ := List.any_eq_true.mp hit
    obtain ⟨p,good,eqn⟩ := b.property s hs
    rw [←eqn] at yes
    exact originalRow T K B sub p good yes
  · exact DiskCovering.N25.Lower.B15.PhaseExtra.original T B K fs sub main

end DiskCovering.N25.Lower.B15.PhaseExtra.Wide
