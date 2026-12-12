module

public import DiskCovering.N29.Lower.B15.Four.EarRemoval
public import DiskCovering.N29.Lower.B18.FanRoles
meta import DiskCovering.N29.Lower.B15.Four.EarRemoval

import Mathlib.Data.Fintype.Powerset
meta import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open DiskCovering.N29.Lower.Classification (FaceSet PhysicalDiagram Rim cyclicEdges diskEdges onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open scoped BigOperators
noncomputable section

/-- Surviving shell vertices are the starts of the reduced boundary edges. -/
def live (B : Finset (Fin 10)) : Finset (Fin 10) := (B.image (fun i => B18.K9.Classification.Eighteen.Chord.slot i 1))ᶜ

def coreNext (B : Finset (Fin 10)) (i : Fin 10) := if i∈B then B18.K9.Classification.Eighteen.Chord.slot i 2 else B18.K9.Classification.Eighteen.Chord.slot i 1
def corePair (B : Finset (Fin 10)) (i : Fin 10) : Finset (Fin 10) := {i,coreNext B i}

def coreFace {n : ℕ} (B : Finset (Fin 10)) (v : Fin 10→Fin n) (i : Fin 10) (z : Fin n) : Finset (Fin n) :=
  {v i,v (coreNext B i),z}

private def finitePairsCheck (E : Finset (Fin 10)) : Bool :=
  !decide (∀ i∈E,B18.K9.Classification.Eighteen.Chord.slot i 1∉E) ||
    (decide ((live E).card+E.card=10) &&
      decide (∀ i∈live E,coreNext E i∈live E ∧ coreNext E i≠i) &&
      decide (∀ i∈live E,∀ j∈E,corePair E i⊆earTriple j → i=j) &&
      decide (∀ i∈E,∀ j : Fin 10,corePair E i≠({j,finRotate 10 j}:Finset (Fin 10))) &&
      decide (∀ i∈live E,∀ j∈live E,corePair E i=corePair E j → i=j) &&
      decide (∀ i∈live E,∀ j∈live E,coreNext E i=coreNext E j → i=j))

private theorem finitePairsChecked : ∀ E : Finset (Fin 10), finitePairsCheck E = true := by
  native_decide

theorem finite_pairs : ∀ E : Finset (Fin 10),(∀ i∈E,B18.K9.Classification.Eighteen.Chord.slot i 1∉E) →
    (live E).card+E.card=10 ∧ (∀ i∈live E,coreNext E i∈live E ∧ coreNext E i≠i) ∧
    (∀ i∈live E,∀ j∈E,corePair E i⊆earTriple j → i=j) ∧
    (∀ i∈E,∀ j : Fin 10,corePair E i≠({j,finRotate 10 j}:Finset (Fin 10))) ∧
    (∀ i∈live E,∀ j∈live E,corePair E i=corePair E j → i=j) ∧
    (∀ i∈live E,∀ j∈live E,coreNext E i=coreNext E j → i=j) := by
  intro E h
  have checked := finitePairsChecked E
  unfold finitePairsCheck at checked
  simpa only [decide_eq_true h, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc] using checked

open scoped Classical

theorem row_step {n : ℕ} {F : FaceSet n} {S O : Finset (Fin n)} {v o : Fin 10→Fin n}
    (P : NineLabels S O F v o) (i : Fin 10) : v (B18.K9.Classification.Eighteen.Chord.slot i 1)∈neighbors F (v i) := by
  have ne : ∀ j : Fin 10,j≠B18.K9.Classification.Eighteen.Chord.slot j 1 := by native_decide
  have one : B18.K9.Classification.Eighteen.Chord.slot i 1=finRotate 10 i := by simpa only [slot_zero] using slot_succ i 0
  apply adjacent_of_face (P.2.2.2 i) (P.1.ne (ne i)) (by simp)
  simp [one]

/-- Each of the new boundary edges comes with its actual original DSS
face, including the second face incident with the base of every removed ear. -/
theorem original_core_faces {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} {v o : Fin 10→Fin n}
    (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (inc : B18.Classification.Eighteen.Marked.RingIncidence D.labels.1 Q v)
    (actual : EarPositions (onBlock D.labels.1 Q) (shell Q (positiveOwners d) D.labels.1) v)
    :
    let F := onBlock D.labels.1 Q
    let B := earStarts F v
    ∀ i∈live B,∃ z∈Q \ shell Q (positiveOwners d) D.labels.1,coreFace B v i z∈F := by
  let F := onBlock D.labels.1 Q
  let S := shell Q (positiveOwners d) D.labels.1
  let B := earStarts F v
  obtain ⟨image,no,_,_⟩ := actual
  obtain ⟨_,next,unique,skip,_,_⟩ := finite_pairs B no
  have sv (i) : v i∈S := by
    change v i ∈ shell Q (positiveOwners d) D.labels.1
    rw [←P.2.1]
    exact Finset.mem_image_of_mem v (Finset.mem_univ i)
  have qv (i) : v i∈Q := (Finset.mem_filter.mp (sv i)).1
  change ∀ i ∈ live B, ∃ z ∈ Q \ S, coreFace B v i z ∈ F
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
    exact Finset.mem_filter.mpr ⟨mem_neighbors.mp outer, by simp [Finset.insert_subset_iff, qv]⟩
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
      have eq : (corePair B i).image v=({j,finRotate 10 j}:Finset (Fin 10)).image v := by simpa [e] using h.symm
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
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff] at contains
      change ({v i,v k,z} : Finset (Fin n)) ⊆ f
      exact Finset.insert_subset_iff.mpr ⟨contains.1,
        Finset.insert_subset_iff.mpr ⟨contains.2, Finset.singleton_subset_iff.mpr zf⟩⟩
    · rw [(D.incidences.faces f original).1]
      change 3≤({v i,v k,z}:Finset (Fin n)).card
      simp [ne,(zne i).symm,(zne k).symm]
  exact ⟨z,deep,id.symm ▸ central⟩

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
