module

public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N27.Lower.B15.Elimination.Ordinary.Compact.Sources
public import DiskCovering.N27.Lower.B15.Elimination.Ordinary.Compact.Block000
public import DiskCovering.N27.Lower.B15.Elimination.Ordinary.Compact.Block001
public import DiskCovering.N27.Lower.B15.Elimination.Ordinary.Compact.Block002
public import DiskCovering.N27.Lower.B15.Elimination.Ordinary.Compact.Block003
public import DiskCovering.N27.Lower.B15.Elimination.Ordinary.Compact.Block004
public import DiskCovering.N27.Lower.B15.Elimination.Ordinary.Compact.Block005

@[expose] public section

namespace DiskCovering.N27.Lower.B15.Elimination.Ordinary.Compact.Residual.B15Ordinary
open DiskCovering.N27.Root (upperRadiusQ)
open DiskCovering.N27.Lower.Residual (Placement)
open Geometry.Basic (length)
open DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical

def chain : DiskCovering.N27.Lower.Residual.GeneralOrdinaryStream.CheckedChain 15 Sources.rows (upperRadiusQ^2) 0 574 :=
  (.cons Block000.range (.cons Block001.range (.cons Block002.range (.cons Block003.range (.cons Block004.range (.cons Block005.range (.empty 574)))))))

def blocks : List {rows : List (Entry 15) //
    rows.all (fun entry : Entry 15 => entry.check (upperRadiusQ^2)) = true} :=
  chain.blocks

def checkedTable : DiskCovering.Exact.Certificate.IndexedBlocks.Checked (fun entry : Entry 15 =>
    entry.check (upperRadiusQ^2) = true) :=
  DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists (fun entry : Entry 15 => entry.check (upperRadiusQ^2)) blocks

def rows : List (Entry 15) := (blocks.map Subtype.val).flatten

private theorem source_rows : rows.map (fun entry => entry.certificate.data) = Sources.rows := by
  change ((chain.blocks.map Subtype.val).flatten).map (fun entry => entry.certificate.data) = Sources.rows
  rw [chain.map_data, DiskCovering.N27.Lower.Residual.GeneralOrdinaryStream.sliceRange_zero_eq Sources.rows Sources.length_checked]

private theorem checkedTable_size : checkedTable.val.size = rows.length :=
  DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists_size_eq (fun entry : Entry 15 => entry.check (upperRadiusQ^2))
    blocks checkedTable rfl rows rfl

theorem rows_length : rows.length = 574 := by
  simpa only [List.length_map, Sources.length_checked] using congrArg List.length source_rows

theorem length_checked : checkedTable.val.size = 574 :=
  checkedTable_size.trans rows_length

def entries (i : Fin 574) : Entry 15 :=
  checkedTable.val.get (i.cast length_checked.symm)

theorem entries_binding (i : Fin 574) :
    entries i = rows.get ⟨i.val, by simpa only [rows_length] using i.isLt⟩ :=
  DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists_get_cast (fun entry : Entry 15 => entry.check (upperRadiusQ^2))
    blocks checkedTable rfl rows rfl length_checked entries (fun _ => rfl) i
    (by simpa only [rows_length] using i.isLt)

abbrev data := Sources.data
theorem data_binding (i : Fin 574) : data i = (entries i).certificate.data :=
  DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists_project_getElem? (fun entry : Entry 15 => entry.check (upperRadiusQ^2))
    blocks checkedTable rfl rows rfl (fun e : Entry 15 => e.certificate.data)
    Sources.rows source_rows length_checked entries (fun _ => rfl) i (data i) (by
      rw [data, Sources.data, List.get_eq_getElem, List.getElem?_eq_getElem])

theorem actual_check (i : Fin 574) : (entries i).check (upperRadiusQ^2) = true :=
  checkedTable.property (i.cast length_checked.symm)

theorem excluded_framed (i : Fin 574) {actualCount : Nat}
    (C : Fin actualCount → Point) (p : Placement actualCount) (s : ℝ)
    (x : DiskCovering.N27.Lower.Residual.OrdinaryEnergy.RVec 15) (origin : ℝ) (reverse : Bool)
    (hp : p.Premises (data i) C s)
    (ha : ∀ j : Fin 15, p.anchors j.val =
      (Real.cos (framedAngle origin reverse (angles x j)),
       Real.sin (framedAngle origin reverse (angles x j))))
    (hx : Deficits x) (hs : s^2 ≤ ((upperRadiusQ^2 : Rat) : ℝ)) : False :=
  (entries i).certificate.sound_framed (upperRadiusQ^2) (actual_check i)
    C p s x origin reverse (by simpa only [data_binding i] using hp) ha hx hs

theorem excluded (i : Fin 574) {actualCount : Nat}
    (C : Fin actualCount → Point) (p : Placement actualCount) (s : ℝ)
    (x : DiskCovering.N27.Lower.Residual.OrdinaryEnergy.RVec 15) (hp : p.Premises (data i) C s)
    (ha : ∀ j : Fin 15, p.anchors j.val = (Real.cos (angles x j),Real.sin (angles x j)))
    (hx : Deficits x) (hs : s^2 ≤ ((upperRadiusQ^2 : Rat) : ℝ)) : False :=
  (entries i).certificate.sound (upperRadiusQ^2) (actual_check i) C p s x
    (by simpa only [data_binding i] using hp) ha hx hs

end DiskCovering.N27.Lower.B15.Elimination.Ordinary.Compact.Residual.B15Ordinary
