module

public import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N27.Lower.Residual.CompactGeneralOrdinarySourceRows
meta import DiskCovering.N27.Lower.Residual.CompactGeneralOrdinarySourceRows
public import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block000
meta import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block000
public import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block001
meta import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block001
public import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block002
meta import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block002
public import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block003
meta import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block003
public import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block004
meta import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block004
public import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block005
meta import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block005
public import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block006
meta import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block006
public import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block007
meta import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block007
public import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block008
meta import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block008
public import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block009
meta import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block009
public import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block010
meta import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block010
public import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block011
meta import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block011
public import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block012
meta import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block012
public import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block013
meta import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block013
public import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block014
meta import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block014
public import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block015
meta import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block015
public import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block016
meta import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block016
public import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block017
meta import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Block017

@[expose] public section

namespace DiskCovering.N27.Residual.AdditionalOrdinary.B14Ten
open GeneralOrdinaryPhysical
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def blocks : List {rows : List (Entry 14) //
    rows.all (fun entry : Entry 14 => entry.check (upperRadiusQ^2)) = true} := [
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

def checkedTable : IndexedBlocks.Checked (fun entry : Entry 14 =>
    entry.check (upperRadiusQ^2) = true) :=
  IndexedBlocks.ofCheckedLists (fun entry : Entry 14 => entry.check (upperRadiusQ^2)) blocks

def rows : List (Entry 14) := (blocks.map Subtype.val).flatten
private def sourceBlocks : List (CompactGeneralOrdinarySourceRows.CheckedSourceBlock 14 Sources.lookup) := [
    ⟨Block000.code, Block000.rows, rfl, Block000.format_checked⟩,
    ⟨Block001.code, Block001.rows, rfl, Block001.format_checked⟩,
    ⟨Block002.code, Block002.rows, rfl, Block002.format_checked⟩,
    ⟨Block003.code, Block003.rows, rfl, Block003.format_checked⟩,
    ⟨Block004.code, Block004.rows, rfl, Block004.format_checked⟩,
    ⟨Block005.code, Block005.rows, rfl, Block005.format_checked⟩,
    ⟨Block006.code, Block006.rows, rfl, Block006.format_checked⟩,
    ⟨Block007.code, Block007.rows, rfl, Block007.format_checked⟩,
    ⟨Block008.code, Block008.rows, rfl, Block008.format_checked⟩,
    ⟨Block009.code, Block009.rows, rfl, Block009.format_checked⟩,
    ⟨Block010.code, Block010.rows, rfl, Block010.format_checked⟩,
    ⟨Block011.code, Block011.rows, rfl, Block011.format_checked⟩,
    ⟨Block012.code, Block012.rows, rfl, Block012.format_checked⟩,
    ⟨Block013.code, Block013.rows, rfl, Block013.format_checked⟩,
    ⟨Block014.code, Block014.rows, rfl, Block014.format_checked⟩,
    ⟨Block015.code, Block015.rows, rfl, Block015.format_checked⟩,
    ⟨Block016.code, Block016.rows, rfl, Block016.format_checked⟩,
    ⟨Block017.code, Block017.rows, rfl, Block017.format_checked⟩]

private def sourceCodes : List String := [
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
    Block012.code,
    Block013.code,
    Block014.code,
    Block015.code,
    Block016.code,
    Block017.code]

private theorem rows_eq_sourceBlocks :
    rows = (sourceBlocks.map IndexedBlocks.DecodedBlock.rows).flatten := by
  dsimp only [rows, blocks, sourceBlocks]
  rfl

private theorem sourceCodes_eq_sourceBlocks :
    sourceCodes = sourceBlocks.map IndexedBlocks.DecodedBlock.code := by
  dsimp only [sourceCodes, sourceBlocks]
  rfl

private theorem source_rows_dataOnly :
    sourceCodes.flatMap (fun c => (CompactGeneralOrdinarySourceRows.decodeDataOnly 14 Sources.lookup c).getD []) = Sources.rows := by
  native_decide

private theorem source_rows : rows.map (fun entry => entry.certificate.data) = Sources.rows := by
  rw [rows_eq_sourceBlocks, CompactGeneralOrdinarySourceRows.checkedBlocks_map_data,
    ← sourceCodes_eq_sourceBlocks]
  exact source_rows_dataOnly

private theorem checkedTable_size : checkedTable.val.size = rows.length :=
  IndexedBlocks.ofCheckedLists_size_eq (fun entry : Entry 14 => entry.check (upperRadiusQ^2))
    blocks checkedTable rfl rows rfl

theorem rows_length : rows.length = 556 := by
  simpa only [List.length_map, Sources.length_checked] using congrArg List.length source_rows

theorem length_checked : checkedTable.val.size = 556 :=
  checkedTable_size.trans rows_length

def entries (i : Fin 556) : Entry 14 :=
  checkedTable.val.get (i.cast length_checked.symm)

theorem entries_binding (i : Fin 556) :
    entries i = rows.get ⟨i.val, by simpa only [rows_length] using i.isLt⟩ :=
  IndexedBlocks.ofCheckedLists_get_cast (fun entry : Entry 14 => entry.check (upperRadiusQ^2))
    blocks checkedTable rfl rows rfl length_checked entries (fun _ => rfl) i
    (by simpa only [rows_length] using i.isLt)

abbrev data := Sources.data
theorem data_binding (i : Fin 556) : data i = (entries i).certificate.data :=
  IndexedBlocks.ofCheckedLists_project_getElem? (fun entry : Entry 14 => entry.check (upperRadiusQ^2))
    blocks checkedTable rfl rows rfl (fun e : Entry 14 => e.certificate.data)
    Sources.rows source_rows length_checked entries (fun _ => rfl) i (data i) (by
      rw [data, Sources.data, List.get_eq_getElem, List.getElem?_eq_getElem])

theorem actual_check (i : Fin 556) : (entries i).check (upperRadiusQ^2) = true :=
  checkedTable.property (i.cast length_checked.symm)

theorem excluded_framed (i : Fin 556) {actualCount : Nat}
    (C : Fin actualCount → Point) (p : Placement actualCount) (s : ℝ)
    (x : OrdinaryEnergy.RVec 14) (origin : ℝ) (reverse : Bool)
    (hp : p.Premises (data i) C s)
    (ha : ∀ j : Fin 14, p.anchors j.val =
      (Real.cos (framedAngle origin reverse (angles x j)),
       Real.sin (framedAngle origin reverse (angles x j))))
    (hx : Deficits x) (hs : s^2 ≤ ((upperRadiusQ^2 : Rat) : ℝ)) : False :=
  (entries i).certificate.sound_framed (upperRadiusQ^2) (actual_check i)
    C p s x origin reverse (by simpa only [data_binding i] using hp) ha hx hs

theorem excluded (i : Fin 556) {actualCount : Nat}
    (C : Fin actualCount → Point) (p : Placement actualCount) (s : ℝ)
    (x : OrdinaryEnergy.RVec 14) (hp : p.Premises (data i) C s)
    (ha : ∀ j : Fin 14, p.anchors j.val = (Real.cos (angles x j),Real.sin (angles x j)))
    (hx : Deficits x) (hs : s^2 ≤ ((upperRadiusQ^2 : Rat) : ℝ)) : False :=
  (entries i).certificate.sound (upperRadiusQ^2) (actual_check i) C p s x
    (by simpa only [data_binding i] using hp) ha hx hs

end DiskCovering.N27.Residual.AdditionalOrdinary.B14Ten
