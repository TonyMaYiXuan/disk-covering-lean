module

public import DiskCovering.N29.Lower.B18.PortExit
public import DiskCovering.N29.Lower.Classification.NinePairOwners
public import DiskCovering.N29.Lower.B18.EarCore
meta import DiskCovering.N29.Lower.B18.PortExit
meta import DiskCovering.N29.Lower.Classification.NinePairOwners
meta import DiskCovering.N29.Lower.B18.EarCore

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (shell)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped BigOperators Classical
noncomputable section

def duplicates {n : ℕ} (o : Fin 9→Fin n) := Finset.univ.filter fun i => o i=o (finRotate 9 i)
def head (B : Finset (Fin 9)) (i : Fin 9) := if slot i 8∈B then slot i 8 else i
def multiplicity (B : Finset (Fin 9)) (i : Fin 9) : ℕ := if i∈B ∨ slot i 8∈B then 2 else 1

private theorem group_slots : ∀ B : Finset (Fin 9),(∀ i∈B,slot i 1∉B) →
    B⊆live B ∧ (∀ i,head B i∈live B) ∧
    (∀ i∈B,finRotate 9 i∉live B) ∧
    (∀ j∈live B,(∑ i∈Finset.univ.filter (fun i => head B i=j),(1:ℚ)/multiplicity B i)=1) := by native_decide

private theorem angles_to_neighbors {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) : ∀ i j,o j=o i → i=j ∨ j=finRotate 9 i ∨ i=finRotate 9 j := by
  have one (i : Fin 9) : slot i 1=finRotate 9 i := by simpa only [slot_zero] using slot_succ i 0
  intro i j eq
  simpa only [one] using same_support_adjacent (D:=D) L W hu P G (DiskCovering.N29.Lower.Classification.SignedShellArea.shell_pos (D:=D) P L W hu) eq

def Members {n : ℕ} (o : Fin 9→Fin n) : Prop :=
  let B := duplicates o
  (∀ i∈B,slot i 1∉B) ∧ B.card≤2 ∧ Set.InjOn o (live B) ∧
    (live B).image o=Finset.univ.image o ∧ ∀ i,o (head B i)=o i

theorem actual_groups {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) : Members o := by
  let B := duplicates o
  let f := DiskCovering.N29.Lower.Classification.NinePair.Typed o P.2.2.1
  have adj := angles_to_neighbors D L W hu P G
  have one (i : Fin 9) : slot i 1=finRotate 9 i := by simpa only [slot_zero] using slot_succ i 0
  have sep (i) (hi : i∈B) (hj : slot i 1∈B) : False := by
    rw [one] at hj
    have h := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2
    have no : ∀ i : Fin 9,¬(i=finRotate 9 (finRotate 9 i) ∨ finRotate 9 (finRotate 9 i)=finRotate 9 i ∨
      i=finRotate 9 (finRotate 9 (finRotate 9 i))) := by native_decide
    exact no i (adj i (finRotate 9 (finRotate 9 i)) h.symm)
  obtain ⟨heads,belong,away,_⟩ := group_slots B sep
  have inj : Set.InjOn o (live B) := by
    intro i hi j hj equal
    rcases adj i j equal.symm with e|rfl|rfl
    · exact e
    · exact (away i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,equal⟩) hj).elim
    · exact (away j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,equal.symm⟩) hi).elim
  have agree (i) : o (head B i)=o i := by
    by_cases h : slot i 8∈B
    · have eq := (Finset.mem_filter.mp h).2
      rw [(show ∀ i : Fin 9,finRotate 9 (slot i 8)=i by native_decide) i] at eq
      simpa [head,h] using eq
    · simp [head,h]
  have typed : Set.InjOn f (B:Set (Fin 9)) := by
    intro i hi j hj eq
    exact inj (heads hi) (heads hj) (congrArg Subtype.val eq)
  have sub : B.image f⊆DiskCovering.N29.Lower.Classification.NinePair.twice f := by
    intro u hit
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hit
    have equal : f (finRotate 9 i)=f i := Subtype.ext (Finset.mem_filter.mp hi).2.symm
    have lower : 1<(DiskCovering.N29.Lower.Classification.NinePair.fiber f (f i)).card := Finset.one_lt_card.mpr
      ⟨i,by simp [DiskCovering.N29.Lower.Classification.NinePair.fiber],finRotate 9 i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,equal⟩,
       (show ∀ i : Fin 9,i≠finRotate 9 i by native_decide) i⟩
    have upper := DiskCovering.N29.Lower.Classification.NinePair.fiber_le_two (D:=D) L W hu P G (f i)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change (DiskCovering.N29.Lower.Classification.NinePair.fiber f (f i)).card≤2 at upper
    omega
  have size := (Finset.card_le_card sub).trans (DiskCovering.N29.Lower.Classification.NinePair.at_most_two_doubles (D:=D) L W hu P G)
  rw [Finset.card_image_of_injOn typed] at size
  refine ⟨sep,size,inj,Finset.Subset.antisymm (Finset.image_subset_image (Finset.subset_univ _)) ?_,agree⟩
  intro u hu
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  exact Finset.mem_image.mpr ⟨head B i,belong i,agree i⟩

/-- The demand counts each distinct physical owner once. Splitting its
footprint evenly among its one or two actual incident slots recovers the
slotwise price appearing in the frozen radial tables. -/
theorem repeated_demand {n : ℕ} {d : Fin n→Point} {r : ℝ}
    (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=18)
    (o : Fin 9→Fin n) (h : Members o) (owner : ∀ i,o i∈positiveOwners d) :
    Real.pi-((9+(duplicates o).card:ℕ):ℝ)*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap≤
      ∑ i,beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (d (o i)))/(multiplicity (duplicates o) i:ℝ) := by
  let B := duplicates o
  let V := live B
  let H := V.image o
  let M i := beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (d (o i)))
  obtain ⟨sep,_,inj,_,agree⟩ := h
  obtain ⟨_,belong,_,price⟩ := group_slots B sep
  have inside : H⊆positiveOwners d := by
    rintro u h; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; exact owner i
  have count : 18-H.card=9+B.card := by
    have c := (finite_pairs B sep).1
    have k : H.card=V.card := Finset.card_image_of_injOn inj
    change V.card+B.card=9 at c; omega
  have total := group_demand L hu hb H inside
  rw [count,Finset.sum_image inj] at total
  have group (j : Fin 9) (hj : j∈V) :
      (∑ i∈Finset.univ.filter (fun i => head B i=j),M i/(multiplicity B i:ℝ))=M j := by
    have amount : (∑ i∈Finset.univ.filter (fun i => head B i=j),(1:ℝ)/multiplicity B i)=1 := by
      have cast := congrArg (fun v : ℚ => (v:ℝ)) (price j hj)
      simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using cast
    calc
      _ = ∑ i∈Finset.univ.filter (fun i => head B i=j),M j*(1/(multiplicity B i:ℝ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have same := (agree i).symm.trans (congrArg o (Finset.mem_filter.mp hi).2)
        simp [M,same,div_eq_mul_inv]
      _ = M j := by rw [←Finset.mul_sum,amount,mul_one]
  have fibers := Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=V) (g:=head B)
    (fun i _ => belong i) (fun i => M i/(multiplicity B i:ℝ))
  rw [Finset.sum_congr rfl group] at fibers
  exact total.trans_eq fibers

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
