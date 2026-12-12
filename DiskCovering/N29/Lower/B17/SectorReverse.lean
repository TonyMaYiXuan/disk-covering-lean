module

public import DiskCovering.N29.Lower.B17.SectorReflection
public import DiskCovering.N29.Lower.B17.SectorProbe
public import DiskCovering.N29.Lower.B17.SectorReverseData
meta import DiskCovering.N29.Lower.B17.SectorReflection
meta import DiskCovering.N29.Lower.B17.SectorProbe
meta import DiskCovering.N29.Lower.B17.SectorReverseData

@[expose] public section

/-! The same 33-row affine certificate on 108 additional words. Reflecting
the *entire* 85-point configuration leaves the real rods unchanged in length.
Only the cyclic labels of the 17 boundary anchors are reversed. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.Sector.Reversed
open Geometry.Basic (length sqNorm)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk

def valid (w : List Int) (q : Witness) : Bool :=
  validFaces w && decide ((segmentSpan q.steps=17 ∧ segmentCost q.steps<1) ∨
    (segmentSpan q.steps=34 ∧ segmentCost q.steps<2)) &&
      chainWith reflectedMaps reflectedPaths (reverseEdges 0 (rods faces w)) q.start q.steps

def checkAll : Bool := reflectedProbes.toList.all fun q =>
  match words[q.index]? with
  | none => false
  | some w => DiskCovering.N29.Lower.B17.B17Unit22.Sector.remaining w q.index && valid w q

theorem checked : checkAll = true := by native_decide

theorem exclude_original_record {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int} {q : Witness}
    (freq : Recurs d mark r K) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (mem : q ∈ reflectedProbes.toList) (hit : words[q.index]? = some w)
    (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) : False := by
  have one := List.all_eq_true.mp (show reflectedProbes.toList.all (fun q =>
    match words[q.index]? with
    | none => false
    | some v => DiskCovering.N29.Lower.B17.B17Unit22.Sector.remaining v q.index && valid v q) = true from checked) q mem
  rw [hit] at one
  obtain ⟨form,steps⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp one).2
  obtain ⟨facesOK,time⟩ := Bool.and_eq_true_iff.mp form
  obtain ⟨p,g,hg,physical,_,_,disk⟩ := realize_original_word_bounded freq cover facesOK H actualFaces
  obtain ⟨u,h⟩ := lift_of_gaps hg
  have refl := reversed_lift h 0
  have disk' (j) : sqNorm (reversePoints 0 p j) ≤ 1 := by
    rw [reversePoints,Geometry.Basic.OrthogonalPhase.reflect_norm]
    exact disk _
  have rds := reversed_edges 0 _ (fun e (he : e ∈ rods faces w) => (physical e he).trans cap)
  exact cycle_impossible refl q (of_decide_eq_true time)
    (chain_boundWith reflectedMaps reflectedPaths refl disk' _ rds q.start q.steps steps)

def named (i : Nat) := reflectedProbes.toList.any fun q => decide (q.index=i)
def remaining (w : List Int) (i : Nat) : Bool := DiskCovering.N29.Lower.B17.B17Unit22.Sector.remaining w i && !named i

theorem remaining_count : (words.zipIdx.filter (fun a => remaining a.1 a.2)).length = 6276 := by native_decide

theorem remaining_original_word {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int}
    (freq : Recurs d mark r K) (hn : n ≤ 29) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hw : w ∈ words) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1)
    (far : (3609/800 : ℝ)*max (length (d (label (site 27)))) (length (d (label (site 28)))) ≤ 3609/800-3)
    (total : (3609/800 : ℝ)*(length (d (label (site 27)))+length (d (label (site 28)))) ≤ 2) :
    ∃ i, words[i]? = some w ∧ remaining w i = true := by
  obtain ⟨i,hit,live⟩ := DiskCovering.N29.Lower.B17.B17Unit22.Sector.remaining_original_word freq hn cover cap hw order H actualFaces far total
  have no : named i = false := by
    by_contra bad
    have yes : named i = true := by cases e : named i <;> simp_all
    obtain ⟨q,mem,num⟩ := List.any_eq_true.mp yes
    have atIndex : q.index=i := of_decide_eq_true num
    have hitQ : words[q.index]?=some w := by rw [atIndex]; exact hit
    exact exclude_original_record (w:=w) (q:=q) freq cover cap mem hitQ H actualFaces
  exact ⟨i,hit,by simp [remaining,live,no]⟩

end DiskCovering.N29.Lower.B17.B17Unit22.Sector.Reversed
