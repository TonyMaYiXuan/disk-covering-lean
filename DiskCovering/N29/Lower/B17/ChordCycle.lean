module

public import DiskCovering.N29.Lower.B17.ChordWalk
public import DiskCovering.N29.Lower.B17.ChordCycleData
meta import DiskCovering.N29.Lower.B17.ChordWalk
meta import DiskCovering.N29.Lower.B17.ChordCycleData

@[expose] public section

/-! Every original word routed to analytic gate 4 has its own physical chord
walk. The 106 distinct vertex paths are shared; each occurrence is rechecked
on that word's own 151 rods and its actual counterclockwise anchor labels. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.ChordCycle
open Geometry.Basic (length vsub)

open DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk DiskCovering.N29.Lower.Classification Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi

def pool : Array Nat := (DiskCovering.N29.Lower.B17.B17Unit22.ChordData.pathPool.decode.getD #[]).map Int.toNat
def packets : Array Nat := (DiskCovering.N29.Lower.B17.B17Unit22.ChordData.records.decode.getD #[]).map Int.toNat

def actualWords : List (List Int × Nat) :=
  words.zipIdx.filter (fun v => decide (codeAt v.2=4))

def recordCheck (w : List Int) (i code : Nat) : Bool :=
  let head := (code/262144)%4096
  let start := head%17
  let sequence := DiskCovering.N29.Lower.B17.B17Unit22.ChordData.seeds.getD (head/34) []
  let seq := if (head%34)/17=0 then sequence else sequence.reverse
  decide (code%262144=i ∧ head/34 < DiskCovering.N29.Lower.B17.B17Unit22.ChordData.seeds.size) && validFaces w &&
    cycleCheck pool (rods faces w) seq start (code/262144/4096)

def checkAll : Bool :=
  decide (actualWords.length = 18968 ∧ packets.size = actualWords.length ∧
    pool.size = 106 ∧ DiskCovering.N29.Lower.B17.B17Unit22.ChordData.seeds.size = 119) &&
    actualWords.zipIdx.all (fun item => recordCheck item.1.1 item.1.2 (packets.getD item.2 0))

theorem checked : checkAll = true := by native_decide

private theorem record_of_original {i : Nat} {w : List Int} (hit : words[i]? = some w)
    (code : codeAt i=4) : ∃ data, recordCheck w i data = true := by
  have hw : (w,i) ∈ actualWords := List.mem_filter.mpr
    ⟨List.mk_mem_zipIdx_iff_getElem?.mpr hit,by simpa using code⟩
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hw
  exact ⟨_,List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 ((w,i),j)
    (List.mk_mem_zipIdx_iff_getElem?.mpr hj)⟩

theorem physical_chord_exit {p : Nat → Point} {g : Fin 17 → ℝ} {r : ℝ}
    {w : List Int} {i : Nat} (hit : words[i]? = some w) (code : codeAt i=4)
    (hr : 0 ≤ r) (hu : r ≤ (upperBound : ℝ)) (gaps : PhysicalGaps p g)
    (actual : ∀ e ∈ rods faces w, length (vsub (p e.1) (p e.2)) ≤ r) : False := by
  obtain ⟨data,h⟩ := record_of_original hit code
  exact cycle_excludes gaps hr hu actual (Bool.and_eq_true_iff.mp h).2

theorem exclude_original_chord {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int} {i : Nat}
    (freq : Recurs d mark r K) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hit : words[i]? = some w) (code : codeAt i=4) (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) : False := by
  obtain ⟨data,h⟩ := record_of_original hit code
  have vf := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  obtain ⟨p,g,hg,rods,_,_⟩ := realize_original_word freq cover vf H actualFaces
  exact cycle_excludes hg cover.1 cap rods (Bool.and_eq_true_iff.mp h).2

end DiskCovering.N29.Lower.B17.B17Unit22.ChordCycle
