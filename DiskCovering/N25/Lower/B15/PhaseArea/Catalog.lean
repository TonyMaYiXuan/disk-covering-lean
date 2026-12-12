module

public import DiskCovering.N25.Lower.B15.PhaseArea.Actual
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N25.Lower.B15.PhaseArea.Block000
public import DiskCovering.N25.Lower.B15.PhaseArea.Block001
public import DiskCovering.N25.Lower.B15.PhaseArea.Block002
public import DiskCovering.N25.Lower.B15.PhaseArea.Block003
public import DiskCovering.N25.Lower.B15.PhaseArea.Block004
public import DiskCovering.N25.Lower.B15.PhaseArea.Block005
public import DiskCovering.N25.Lower.B15.PhaseArea.Block006
public import DiskCovering.N25.Lower.B15.PhaseArea.Block007
public import DiskCovering.N25.Lower.B15.PhaseArea.Block008
public import DiskCovering.N25.Lower.B15.PhaseArea.Block009

@[expose] public section

namespace DiskCovering.N25.Lower.B15.PhaseArea
open DiskCovering.Geometry.Basic (length)

abbrev Row := PhaseArea.Entry
abbrev accept : Row → Bool := PhaseArea.accepted PhaseArea.arcs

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
    ⟨Block009.publication.val.rows,Block009.publication.val.checked⟩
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

def publicBlocks : List (Public arcs) := [
    Block000.publication.val,
    Block001.publication.val,
    Block002.publication.val,
    Block003.publication.val,
    Block004.publication.val,
    Block005.publication.val,
    Block006.publication.val,
    Block007.publication.val,
    Block008.publication.val,
    Block009.publication.val
  ]

def shapes : List Shape := ([
    Block000.shapes,
    Block001.shapes,
    Block002.shapes,
    Block003.shapes,
    Block004.shapes,
    Block005.shapes,
    Block006.shapes,
    Block007.shapes,
    Block008.shapes,
    Block009.shapes
  ] : List (List Shape)).flatten

private theorem align (bs : List (Public arcs)) :
    (bs.flatMap Public.rows).map Entry.shape=bs.flatMap Public.shapes := by
  induction bs with
  | nil => rfl
  | cons b rest ih => simp only [List.flatMap_cons,List.map_append,b.aligned,ih]

private theorem physical_shapes : actual.map Entry.shape=shapes := by
  change (publicBlocks.flatMap Public.rows).map Entry.shape=shapes
  rw [align]
  simp only [publicBlocks,shapes,List.flatMap_cons,List.flatMap_nil,List.flatten_cons,List.flatten_nil,
    List.append_nil,
    Block000.publication.property,
    Block001.publication.property,
    Block002.publication.property,
    Block003.publication.property,
    Block004.publication.property,
    Block005.publication.property,
    Block006.publication.property,
    Block007.publication.property,
    Block008.publication.property,
    Block009.publication.property]

def phaseAreaLookup (w : K9.Exterior.NineExterior.Word) (faces : Finset (Finset Nat)) : Bool :=
  shapes.any fun s=>s.accepts w faces

theorem phaseAreaOriginal {ρ : ℝ} {C : DiskCovering.N25.Lower.Classification.Prepared25 ρ} {w : K9.Exterior.NineExterior.Word}
    (T : K9.Exterior.NineExterior.SparseOriginal C w) (K : K9.Exterior.NineExterior.CoreLabels T)
    (hit : phaseAreaLookup w K.faces=true) : False := by
  obtain ⟨s,mem,ok⟩ := List.any_eq_true.mp hit
  rw [←physical_shapes] at mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  exact original T K arcs ArcCheck.approved r (checked_of_mem r hr) ok

theorem phaseAreaSubset {ρ : ℝ} {C : DiskCovering.N25.Lower.Classification.Prepared25 ρ} {w : K9.Exterior.NineExterior.Word}
    (T : K9.Exterior.NineExterior.SparseOriginal C w) (K : K9.Exterior.NineExterior.CoreLabels T)
    (fs : Finset (Finset Nat)) (sub : fs⊆K.faces) (hit : phaseAreaLookup w fs=true) : False := by
  obtain ⟨s,h,found⟩ := List.any_eq_true.mp hit
  apply phaseAreaOriginal T K
  exact List.any_eq_true.mpr ⟨s,h,s.accepts_mono w sub found⟩

end DiskCovering.N25.Lower.B15.PhaseArea
