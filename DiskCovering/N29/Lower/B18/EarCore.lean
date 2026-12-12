module

public import DiskCovering.N29.Lower.B18.EarPositions
public import DiskCovering.N29.Lower.B18.FanRoles
meta import DiskCovering.N29.Lower.B18.EarPositions
meta import DiskCovering.N29.Lower.B18.FanRoles

import Mathlib.Data.Fintype.Powerset
meta import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord
open K9.Classification.Eighteen.Chord (NineLabels slot)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim cyclicEdges diskEdges onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (mem_neighbors neighbors shell)
open scoped BigOperators
noncomputable section

/-- Surviving shell vertices are the starts of the reduced boundary edges. -/
def live (B : Finset (Fin 9)) : Finset (Fin 9) := (B.image (fun i => slot i 1))ᶜ

def coreNext (B : Finset (Fin 9)) (i : Fin 9) := if i∈B then slot i 2 else slot i 1
def corePair (B : Finset (Fin 9)) (i : Fin 9) : Finset (Fin 9) := {i,coreNext B i}

def coreFace {n : ℕ} (B : Finset (Fin 9)) (v : Fin 9→Fin n) (i : Fin 9) (z : Fin n) : Finset (Fin n) :=
  {v i,v (coreNext B i),z}

private def finitePairsCheck (E : Finset (Fin 9)) : Bool :=
  !decide (∀ i∈E,slot i 1∉E) ||
    (decide ((live E).card+E.card=9) &&
      decide (∀ i∈live E,coreNext E i∈live E ∧ coreNext E i≠i) &&
      decide (∀ i∈live E,∀ j∈E,corePair E i⊆earTriple j → i=j) &&
      decide (∀ i∈E,∀ j : Fin 9,corePair E i≠({j,finRotate 9 j}:Finset (Fin 9))) &&
      decide (∀ i∈live E,∀ j∈live E,corePair E i=corePair E j → i=j) &&
      decide (∀ i∈live E,∀ j∈live E,coreNext E i=coreNext E j → i=j))

private theorem finitePairsChecked : ∀ E : Finset (Fin 9), finitePairsCheck E = true := by
  native_decide

theorem finite_pairs : ∀ E : Finset (Fin 9),(∀ i∈E,slot i 1∉E) →
    (live E).card+E.card=9 ∧ (∀ i∈live E,coreNext E i∈live E ∧ coreNext E i≠i) ∧
    (∀ i∈live E,∀ j∈E,corePair E i⊆earTriple j → i=j) ∧
    (∀ i∈E,∀ j : Fin 9,corePair E i≠({j,finRotate 9 j}:Finset (Fin 9))) ∧
    (∀ i∈live E,∀ j∈live E,corePair E i=corePair E j → i=j) ∧
    (∀ i∈live E,∀ j∈live E,coreNext E i=coreNext E j → i=j) := by
  intro E h
  have checked := finitePairsChecked E
  unfold finitePairsCheck at checked
  simpa only [decide_eq_true h, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc] using checked

open scoped Classical

/-- Each of the new boundary edges comes with its actual original DSS
face, including the second face incident with the base of every removed ear. -/
theorem original_core_faces {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} {v o : Fin 9→Fin n}
    (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (inc : DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.RingIncidence D.labels.1 Q v)
    (actual : EarPositions (onBlock D.labels.1 Q) (shell Q (positiveOwners d) D.labels.1) v)
    {x y : Fin n} (pair : Q \ shell Q (positiveOwners d) D.labels.1={x,y}) :
    let F := onBlock D.labels.1 Q
    let B := earStarts F v
    ∀ i∈live B,coreFace B v i x∈F ∨ coreFace B v i y∈F := by
  let F := onBlock D.labels.1 Q
  let S := shell Q (positiveOwners d) D.labels.1
  let B := earStarts F v
  obtain ⟨image,no,_,_⟩ := actual
  obtain ⟨_,next,unique,skip,_,_⟩ := finite_pairs B no
  have sv (i) : v i∈S := by
    change v i ∈ shell Q (positiveOwners d) D.labels.1
    rw [← P.2.1]
    exact Finset.mem_image_of_mem v (Finset.mem_univ i)
  have qv (i) : v i∈Q := (Finset.mem_filter.mp (sv i)).1
  change ∀ i ∈ live B, coreFace B v i x ∈ F ∨ coreFace B v i y ∈ F
  intro i hi
  let k := coreNext B i
  let e := (corePair B i).image v
  let C := F.filter (fun f => e⊆f)
  have ne : v i≠v k := P.1.ne (next i hi).2.symm
  have labels : e={v i,v k} := by simp [e,corePair,k]
  have outer : v k∈neighbors D.labels.1 (v i) := by
    by_cases b : i∈B
    · have h : twoStepFace v i∈F := (Finset.mem_filter.mp b).2
      apply adjacent_of_face (Finset.mem_filter.mp h).1 ne (by simp [twoStepFace])
      simp [k,coreNext,b,twoStepFace]
    · simpa only [k,coreNext,ite_eq_right b] using row_step P i
  have edge : e∈onBlock (diskEdges D.labels.1) Q := by
    rw [labels]
    refine Finset.mem_filter.mpr ⟨mem_neighbors.mp outer, ?_⟩
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨qv i, qv k⟩
  have count : C.card=if e∈cyclicEdges v then 1 else 2 := inc e edge
  have ess (f : Finset (Fin n)) (hf : f∈C) (sub : f⊆S) : i∈B ∧ f=twoStepFace v i := by
    obtain ⟨ff,has⟩ := Finset.mem_filter.mp hf
    have m : f∈B.image (twoStepFace v) := image.symm ▸ Finset.mem_filter.mpr ⟨ff,sub⟩
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp m
    have incl : (corePair B i).image v⊆(earTriple j).image v := by
      change e⊆_
      simpa [earTriple,twoStepFace] using (eq.symm ▸ has : e⊆twoStepFace v j)
    have h := unique i hi j hj ((Finset.image_subset_image_iff P.1).mp incl)
    subst j
    exact ⟨hj,eq.symm⟩
  have other : ∃ f∈C,¬ f⊆S := by
    by_contra! bad
    have pos : 0<C.card := by rw [count]; split <;> decide
    obtain ⟨f,mem⟩ := Finset.card_pos.mp pos
    obtain ⟨b,_⟩ := ess f mem (bad f mem)
    have interior : e∉cyclicEdges v := by
      intro h
      obtain ⟨j,_,h⟩ := Finset.mem_image.mp h
      have eq : (corePair B i).image v=({j,finRotate 9 j}:Finset (Fin 9)).image v := by simpa [e] using h.symm
      exact skip i b j (Finset.image_injective P.1 eq)
    rw [ite_eq_right interior] at count
    have single : C.card≤1 := Finset.card_le_one.mpr fun u hu z hz =>
      ((ess _ hu (bad _ hu)).2).trans (ess _ hz (bad _ hz)).2.symm
    omega
  obtain ⟨f,hf,notAll⟩ := other
  obtain ⟨central,contains⟩ := Finset.mem_filter.mp hf
  obtain ⟨original,subQ⟩ := Finset.mem_filter.mp central
  obtain ⟨z,zf,notShell⟩ := Finset.not_subset.mp notAll
  have deep : z∈Q \ S := Finset.mem_sdiff.mpr ⟨subQ zf,notShell⟩
  have zne (j) : z≠v j := fun h => notShell (h.symm ▸ sv j)
  have id : coreFace B v i z=f := by
    apply Finset.eq_of_subset_of_card_le
    · rw [labels] at contains
      have hi' := contains (by simp : v i ∈ ({v i,v k}:Finset (Fin n)))
      have hk' := contains (by simp : v k ∈ ({v i,v k}:Finset (Fin n)))
      intro p hp
      simp only [coreFace, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact hi'
      · exact hk'
      · exact zf
    · rw [(D.incidences.faces f original).1]
      change 3≤({v i,v k,z}:Finset (Fin n)).card
      have no : v i ∉ ({v k,z}:Finset (Fin n)) := by simp [ne, (zne i).symm]
      rw [Finset.card_insert_of_notMem no, Finset.card_pair (zne k).symm]
  rw [pair] at deep
  simp only [Finset.mem_insert,Finset.mem_singleton] at deep
  rcases deep with rfl|rfl
  · exact Or.inl (id.symm ▸ central)
  · exact Or.inr (id.symm ▸ central)

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord
