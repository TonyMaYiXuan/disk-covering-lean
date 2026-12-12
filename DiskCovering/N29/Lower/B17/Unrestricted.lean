module

public import DiskCovering.N29.Lower.B17.SectorReverse
meta import DiskCovering.N29.Lower.B17.SectorReverse

@[expose] public section

/-! The two original switch packets contain ten distinct words. Two of
them already lie in retained rectangles. Only eight routed words need the
special deep-center inequalities. All others can be removed from the unrestricted matched real
diagram with its original face incidences and actual order alone. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.Unrestricted
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix

def switchIndex (i : Nat) : Bool := decide (100 ≤ codeAt i ∧ codeAt i < 102)
def possible (w : List Int) (i : Nat) : Bool := Sector.Reversed.remaining w i || switchIndex i

theorem possible_count : (words.zipIdx.filter (fun v => possible v.1 v.2)).length=6284 := by native_decide

private theorem switch_witnesses : switchPackets.toList.all (fun q => q.cases.all fun c =>
    decide (words[c.index]? = some c.word) && (switchIndex c.index ||
      sourceRows.toList.any (fun row => decide (row.key ∉ retired) && containsWord row c.word))) = true := by native_decide

private theorem packet_mem (a : Array Packet) {i : Nat} (hi : i < a.size) : a[i]! ∈ a.toList := by
  rw [getElem!_pos a i hi]
  exact Array.getElem_mem_toList hi

theorem from_analytic {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int} {i : Nat}
    (freq : Recurs d mark r K) (hn : n ≤ 29) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (order : Listed (positiveOwners d) K.2 (rimOrder label)) (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1)
    (hit : words[i]? = some w) (lo : 1 ≤ codeAt i) (hi : codeAt i ≤ 12) :
    Sector.Reversed.remaining w i = true := by
  have nc : codeAt i ≠ 4 := fun c => DiskCovering.N29.Lower.B17.B17Unit22.ChordCycle.exclude_original_chord freq cover cap hit c H actualFaces
  have no : DiskCovering.N29.Lower.B17.B17Unit22.ChordOverlay.programAt i=0 := by
    by_contra bad
    exact DiskCovering.N29.Lower.B17.B17Unit22.ChordOverlay.exclude_original_overlap freq cover cap hit bad H actualFaces
  have ch : DiskCovering.N29.Lower.B17.B17Unit22.ChordOverlay.remaining i = true := decide_eq_true ⟨lo,hi,nc,no⟩
  have deg := DiskCovering.N29.Lower.B17.B17Unit22.InteriorDegree.no_tip_at_remaining freq hn order actualFaces hit ch
  have s₁ : DiskCovering.N29.Lower.B17.B17Unit22.Sector.named i = false := by
    by_contra bad
    have yes : DiskCovering.N29.Lower.B17.B17Unit22.Sector.named i = true := by cases e : DiskCovering.N29.Lower.B17.B17Unit22.Sector.named i <;> simp_all
    obtain ⟨q,mem,num⟩ := List.any_eq_true.mp yes
    have atIndex : q.index=i := of_decide_eq_true num
    have hitQ : words[q.index]?=some w := by rw [atIndex]; exact hit
    exact DiskCovering.N29.Lower.B17.B17Unit22.Sector.exclude_original_record (w:=w) (q:=q) freq cover cap mem hitQ H actualFaces
  have s₂ : Sector.Reversed.named i = false := by
    by_contra bad
    have yes : Sector.Reversed.named i = true := by cases e : Sector.Reversed.named i <;> simp_all
    obtain ⟨q,mem,num⟩ := List.any_eq_true.mp yes
    have atIndex : q.index=i := of_decide_eq_true num
    have hitQ : words[q.index]?=some w := by rw [atIndex]; exact hit
    exact Sector.Reversed.exclude_original_record (w:=w) (q:=q) freq cover cap mem hitQ H actualFaces
  simp [Sector.Reversed.remaining,DiskCovering.N29.Lower.B17.B17Unit22.Sector.remaining,DiskCovering.N29.Lower.B17.B17Unit22.InteriorDegree.remaining,ch,deg,s₁,s₂]

theorem possible_original_word {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int}
    (freq : Recurs d mark r K) (hn : n ≤ 29) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hw : w ∈ words) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) :
    ∃ i, words[i]? = some w ∧ possible w i = true := by
  by_contra none
  apply exclude_of_exits hw
  · intro i hit lo hi _
    have live := from_analytic freq hn cover cap order H actualFaces hit lo hi
    exact none ⟨i,hit,by simp [possible,live]⟩
  · intro j row hrow _ keep paid
    have mem : row ∈ sourceRows.toList := Array.mem_toList_iff.mpr
      (Array.mem_iff_getElem?.mpr ⟨j,hrow⟩)
    exact DiskCovering.N29.Lower.B17.B17Unit22.SparseFull.exclude_original_rectangle freq cover cap mem keep hw paid H actualFaces
  · intro j hj c hc same
    subst w
    obtain ⟨atIndex,paid⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp
      (List.all_eq_true.mp switch_witnesses _ (packet_mem switchPackets (by exact hj))) c hc)
    rcases Bool.or_eq_true_iff.mp paid with special | rectangle
    · exact none ⟨c.index,of_decide_eq_true atIndex,by simp [possible,special]⟩
    · obtain ⟨row,mem,supported⟩ := List.any_eq_true.mp rectangle
      obtain ⟨keep,hit⟩ := Bool.and_eq_true_iff.mp supported
      exact DiskCovering.N29.Lower.B17.B17Unit22.SparseFull.exclude_original_rectangle freq cover cap mem (of_decide_eq_true keep) hw hit H actualFaces
  · intro j hj c hc same
    subst w
    exact DiskCovering.N29.Lower.B17.B17Unit22.SparseFull.exclude_original_donor freq cover cap (packet_mem donorPackets (by exact hj)) hc H actualFaces

end DiskCovering.N29.Lower.B17.B17Unit22.Unrestricted
