module

public import DiskCovering.N29.Lower.B18.TwoDeep
meta import DiskCovering.N29.Lower.B18.TwoDeep

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord
open K9.Classification.Eighteen.Chord (NineLabels slot)
open DiskCovering.N29.Lower.Classification (Autonomous FaceSet PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (neighbors shell)
open scoped BigOperators Classical
noncomputable section

/-- The index is the start of the two-step run. Its middle index is the ear tip. -/
def earTriple (i : Fin 9) : Finset (Fin 9) := {i,slot i 1,slot i 2}

def earStarts {n : ℕ} (F : FaceSet n) (v : Fin 9→Fin n) : Finset (Fin 9) :=
  Finset.univ.filter fun i => twoStepFace v i∈F

def EarPositions {n : ℕ} (F : FaceSet n) (S : Finset (Fin n)) (v : Fin 9→Fin n) : Prop :=
  (earStarts F v).image (twoStepFace v)=F.filter (fun f => f⊆S) ∧
  (∀ i∈earStarts F v,slot i 1∉earStarts F v) ∧
  (earStarts F v).card=(F.filter (fun f => f⊆S)).card ∧ (earStarts F v).card≤4

private theorem triple_image {n : ℕ} (v : Fin 9→Fin n) (i : Fin 9) :
    (earTriple i).image v=twoStepFace v i := by simp [earTriple,twoStepFace]

private theorem shape : ∀ A : Finset (Fin 9),A.card=3 →
    (∀ i∈A,∀ j∈A,i≠j → j=slot i 1 ∨ i=slot j 1 ∨ j=slot i 2 ∨ i=slot j 2) →
    ∃ i,A=earTriple i := by native_decide

/-- Every actual SSS face is one consecutive triple on the same frozen
shell. The perimeter already has an exterior triangle, so two consecutive
two-step triples cannot both occur. -/
theorem original_ear_positions {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    {v o : Fin 9→Fin n}
    (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (short : ∀ i j : Fin 9,v j∈neighbors D.labels.1 (v i) →
      j=slot i 1 ∨ i=slot j 1 ∨ j=slot i 2 ∨ i=slot j 2) :
    EarPositions (onBlock D.labels.1 Q) (shell Q (positiveOwners d) D.labels.1) v := by
  let F := onBlock D.labels.1 Q
  let S := shell Q (positiveOwners d) D.labels.1
  let B := earStarts F v
  have sv (i) : v i∈S := by
    change v i ∈ shell Q (positiveOwners d) D.labels.1
    rw [← P.2.1]
    exact Finset.mem_image_of_mem v (Finset.mem_univ i)
  have inj : Function.Injective (twoStepFace v) := by
    intro i j e
    have number : Function.Injective earTriple := by native_decide
    exact number (Finset.image_injective P.1 ((triple_image v i).trans (e.trans (triple_image v j).symm)))
  have image : B.image (twoStepFace v)=F.filter (fun f => f⊆S) := by
    ext f
    constructor
    · intro hf
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, ?_⟩
      intro j hj
      simp only [twoStepFace, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> exact sv _
    · intro hf
      obtain ⟨mem,sub⟩ := Finset.mem_filter.mp hf
      have original := (Finset.mem_filter.mp mem).1
      have all : (indices v f).image v=f := by
        ext k
        simp only [indices,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
        constructor
        · rintro ⟨i,h,rfl⟩; exact h
        · intro hk
          have inS := sub hk
          change k∈shell Q (positiveOwners d) D.labels.1 at inS
          rw [←P.2.1] at inS
          obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inS
          exact ⟨i,hk,rfl⟩
      have size : (indices v f).card=3 := by
        rw [←Finset.card_image_of_injective _ P.1,all]
        exact (D.incidences.faces f original).1
      obtain ⟨i,eqn⟩ := shape _ size (fun i hi j hj ne => short i j
        (adjacent_of_face original (P.1.ne ne) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2))
      rw [eqn,triple_image] at all
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,all.symm ▸ mem⟩,all⟩
  have separated (i : Fin 9) (h : i∈B) (h' : slot i 1∈B) : False := by
    let k := slot i 1
    let T := F.filter (fun f => v k∈f ∧ v (slot k 1)∈f)
    have k1 : slot k 1=slot i 2 := slot_add i 1 1
    have f : twoStepFace v i∈T := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).2,by simp [twoStepFace,k1,k]⟩
    have f' : twoStepFace v k∈T := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h').2,by simp [twoStepFace]⟩
    have ne : ∀ i : Fin 9,i≠slot i 1 := by native_decide
    have lb := Finset.one_lt_card_iff.mpr ⟨_,_,f,f',inj.ne (ne i)⟩
    exact (not_lt_of_ge (perimeter_at_most_one D A P k)) lb
  have count := congrArg Finset.card image
  rw [Finset.card_image_of_injective _ inj] at count
  exact ⟨image,separated,count,(show ∀ T : Finset (Fin 9),
    (∀ i∈T,slot i 1∉T) → T.card≤4 by native_decide) B separated⟩

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord
