module

public import DiskCovering.N29.Lower.B15.Four.Chord
meta import DiskCovering.N29.Lower.B15.Four.Chord

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open DiskCovering.N29.Lower.Classification (Autonomous FaceSet PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section

def indices {n : ℕ} (v : Fin 10→Fin n) (f : Finset (Fin n)) := Finset.univ.filter fun i=>v i∈f
def twoStepFace {n : ℕ} (v : Fin 10→Fin n) (i : Fin 10) : Finset (Fin n) := {v i,v (B18.K9.Classification.Eighteen.Chord.slot i 1),v (B18.K9.Classification.Eighteen.Chord.slot i 2)}
theorem perimeter_at_most_one {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    {v o : Fin 10→Fin n}
    (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (i : Fin 10) :
    ((onBlock D.labels.1 Q).filter (fun f => v i∈f ∧ v (B18.K9.Classification.Eighteen.Chord.slot i 1)∈f)).card≤1 := by
  let a := v i
  let b := v (B18.K9.Classification.Eighteen.Chord.slot i 1)
  let F := D.labels.1.filter (fun f => a∈f ∧ b∈f)
  let f : Finset (Fin n) := {a,b,o i}
  have one : B18.K9.Classification.Eighteen.Chord.slot i 1=finRotate 10 i := by simpa only [slot_zero] using slot_succ i 0
  have fmem : f∈F := by
    apply Finset.mem_filter.mpr
    exact ⟨by simpa [f,a,b,one] using P.2.2.2 i,by simp [f]⟩
  have sub : (onBlock D.labels.1 Q).filter (fun g => a∈g ∧ b∈g) ⊆ F.erase f := by
    intro g hg
    obtain ⟨hg,hpair⟩ := Finset.mem_filter.mp hg
    obtain ⟨hmem,hQ⟩ := Finset.mem_filter.mp hg
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_filter.mpr ⟨hmem,hpair⟩⟩
    rintro rfl
    exact Finset.disjoint_left.mp A.nonowners (hQ (by simp [f])) (P.2.2.1 i)
  have ne : ∀ j : Fin 10,j≠B18.K9.Classification.Eighteen.Chord.slot j 1 := by native_decide
  have hc : F.card≤2 := pair_at_most_two D (P.1.ne (ne i))
  have card := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem fmem] at card
  change ((onBlock D.labels.1 Q).filter (fun g => a∈g ∧ b∈g)).card ≤ 1
  exact card.trans (by omega)

/-- The index is the start of the two-step run. Its middle index is the ear tip. -/
def earTriple (i : Fin 10) : Finset (Fin 10) := {i,B18.K9.Classification.Eighteen.Chord.slot i 1,B18.K9.Classification.Eighteen.Chord.slot i 2}

def earStarts {n : ℕ} (F : FaceSet n) (v : Fin 10→Fin n) : Finset (Fin 10) :=
  Finset.univ.filter fun i => twoStepFace v i∈F

def EarPositions {n : ℕ} (F : FaceSet n) (S : Finset (Fin n)) (v : Fin 10→Fin n) : Prop :=
  (earStarts F v).image (twoStepFace v)=F.filter (fun f => f⊆S) ∧
  (∀ i∈earStarts F v,B18.K9.Classification.Eighteen.Chord.slot i 1∉earStarts F v) ∧
  (earStarts F v).card=(F.filter (fun f => f⊆S)).card ∧ (earStarts F v).card≤5

private theorem triple_image {n : ℕ} (v : Fin 10→Fin n) (i : Fin 10) :
    (earTriple i).image v=twoStepFace v i := by simp [earTriple,twoStepFace]

private theorem shape : ∀ A : Finset (Fin 10),A.card=3 →
    (∀ i∈A,∀ j∈A,i≠j → j=B18.K9.Classification.Eighteen.Chord.slot i 1 ∨ i=B18.K9.Classification.Eighteen.Chord.slot j 1 ∨ j=B18.K9.Classification.Eighteen.Chord.slot i 2 ∨ i=B18.K9.Classification.Eighteen.Chord.slot j 2) →
    ∃ i,A=earTriple i := by native_decide

/-- Every actual SSS face is one consecutive triple on the same frozen
shell. The perimeter already has an exterior triangle, so two consecutive
two-step triples cannot both occur. -/
theorem original_ear_positions {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    {v o : Fin 10→Fin n}
    (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (short : ∀ i j : Fin 10,v j∈neighbors D.labels.1 (v i) →
      j=B18.K9.Classification.Eighteen.Chord.slot i 1 ∨ i=B18.K9.Classification.Eighteen.Chord.slot j 1 ∨ j=B18.K9.Classification.Eighteen.Chord.slot i 2 ∨ i=B18.K9.Classification.Eighteen.Chord.slot j 2) :
    EarPositions (onBlock D.labels.1 Q) (shell Q (positiveOwners d) D.labels.1) v := by
  let F := onBlock D.labels.1 Q
  let S := shell Q (positiveOwners d) D.labels.1
  let B := earStarts F v
  have sv (i) : v i∈S := by
    change v i ∈ shell Q (positiveOwners d) D.labels.1
    rw [←P.2.1]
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
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2,by simp [twoStepFace, Finset.insert_subset_iff, sv]⟩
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
  have separated (i : Fin 10) (h : i∈B) (h' : B18.K9.Classification.Eighteen.Chord.slot i 1∈B) : False := by
    let k := B18.K9.Classification.Eighteen.Chord.slot i 1
    let T := F.filter (fun f => v k∈f ∧ v (B18.K9.Classification.Eighteen.Chord.slot k 1)∈f)
    have k1 : B18.K9.Classification.Eighteen.Chord.slot k 1=B18.K9.Classification.Eighteen.Chord.slot i 2 := slot_add i 1 1
    have f : twoStepFace v i∈T := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).2,by simp [twoStepFace,k1,k]⟩
    have f' : twoStepFace v k∈T := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h').2,by simp [twoStepFace]⟩
    have ne : ∀ i : Fin 10,i≠B18.K9.Classification.Eighteen.Chord.slot i 1 := by native_decide
    have lb := Finset.one_lt_card_iff.mpr ⟨_,_,f,f',inj.ne (ne i)⟩
    exact (not_lt_of_ge (perimeter_at_most_one D A P k)) lb
  have count := congrArg Finset.card image
  rw [Finset.card_image_of_injective _ inj] at count
  exact ⟨image,separated,count,(show ∀ T : Finset (Fin 10),
    (∀ i∈T,B18.K9.Classification.Eighteen.Chord.slot i 1∉T) → T.card≤5 by native_decide) B separated⟩

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
