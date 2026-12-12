module

public import DiskCovering.N29.Lower.B17.ChordCycle
public import DiskCovering.N29.Lower.B17.ChordOverlayData
public import DiskCovering.N29.Lower.B17.SparseDispatch
meta import DiskCovering.N29.Lower.B17.ChordCycle
meta import DiskCovering.N29.Lower.B17.ChordOverlayData
meta import DiskCovering.N29.Lower.B17.SparseDispatch

@[expose] public section

/-! Reuse the verified source chord programs on their physical overlaps with
the first three analytic gates. The original route and each supplementary
certificate have separate indices, both bound to the original ordered word. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.ChordOverlay
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk DiskCovering.N29.Lower.B17.B17Unit22.ChordCycle DiskCovering.N29.Lower.B17.B17Unit22.SparseFull DiskCovering.N29.Lower.Classification Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi

def unpack (v : Exact.Certificate.CompactData.Payload) : Array Nat := (v.decode.getD #[]).map Int.toNat
def assign := unpack DiskCovering.N29.Lower.B17.B17Unit22.ChordOverlayData.assignments
def pool := unpack DiskCovering.N29.Lower.B17.B17Unit22.ChordOverlayData.paths
def programs := unpack DiskCovering.N29.Lower.B17.B17Unit22.ChordOverlayData.programs

def programAt (i : Nat) := assign.getD i 0

def valid (w : List Int) (i : Nat) : Bool :=
  let tag := programAt i
  let code := programs.getD (tag-1) 0
  let head := code%4096
  let seq := DiskCovering.N29.Lower.B17.B17Unit22.ChordData.seeds.getD (head/34) []
  let directed := if (head%34)/17=0 then seq else seq.reverse
  decide (1 ≤ tag ∧ tag ≤ programs.size ∧ 1 ≤ codeAt i ∧ codeAt i ≤ 3 ∧ head/34 < DiskCovering.N29.Lower.B17.B17Unit22.ChordData.seeds.size) &&
    validFaces w && cycleCheck pool (rods faces w) directed (head%17) (code/4096)

def checkAll : Bool :=
  let items := words.zipIdx
  decide (assign.size = items.length) &&
    items.all (fun v => decide (programAt v.2=0) || valid v.1 v.2)

theorem checked : checkAll = true := by native_decide

def remaining (i : Nat) : Bool :=
  decide (1 ≤ codeAt i ∧ codeAt i ≤ 12 ∧ codeAt i ≠ 4 ∧ programAt i = 0)

theorem remaining_count :
    ((List.range routeCount).filter remaining).length = 11083 ∧
    ((List.range routeCount).filter (fun i => decide (codeAt i=1 ∧ programAt i≠0))).length = 93707 ∧
    ((List.range routeCount).filter (fun i => decide (codeAt i=2 ∧ programAt i≠0))).length = 1948 ∧
    ((List.range routeCount).filter (fun i => decide (codeAt i=3 ∧ programAt i≠0))).length = 47445 := by
  native_decide

theorem exclude_original_overlap {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int} {i : Nat}
    (freq : Recurs d mark r K) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hit : words[i]? = some w) (paid : programAt i ≠ 0) (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) : False := by
  have each := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 (w,i)
    (List.mk_mem_zipIdx_iff_getElem?.mpr hit)
  rcases Bool.or_eq_true_iff.mp each with no | ok
  · exact paid (of_decide_eq_true no)
  · have vf := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    obtain ⟨p,g,hg,es,_,_⟩ := realize_original_word freq cover vf H actualFaces
    exact cycle_excludes hg cover.1 cap es (Bool.and_eq_true_iff.mp ok).2

/-- On the checked source labels a covering can now reach at most 11,083
of the 179,256 original words. The original geometric branch match still
supplies the two actual comparison-circle deep radial bounds. -/
theorem remaining_original_word {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int}
    (freq : Recurs d mark r K) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hw : w ∈ words) (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1)
    (far : (3609/800 : ℝ)*max (length (d (label (site 27)))) (length (d (label (site 28)))) ≤ 3609/800-3)
    (total : (3609/800 : ℝ)*(length (d (label (site 27)))+length (d (label (site 28)))) ≤ 2) :
    ∃ i, words[i]? = some w ∧ remaining i = true := by
  obtain ⟨i,hit,lo,hi,_⟩ := physical_word_at_analytic_exit freq cover cap hw H actualFaces far total
  have non4 : codeAt i ≠ 4 := fun bad => exclude_original_chord freq cover cap hit bad H actualFaces
  have nop : programAt i = 0 := by
    by_contra paid
    exact exclude_original_overlap freq cover cap hit paid H actualFaces
  exact ⟨i,hit,decide_eq_true ⟨lo,hi,non4,nop⟩⟩

end DiskCovering.N29.Lower.B17.B17Unit22.ChordOverlay
